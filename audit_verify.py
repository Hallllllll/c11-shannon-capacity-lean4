"""Independently audit the weighted substitution certificate.

This checker queries tries for forbidden intersections and evaluates each
table row as a sparse polynomial. It shares no code with verify.py and
verifies the C11 release against its own published reference and target.
"""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from math import gcd
import re
import sys


# Protti v0.5.0, released C11 R10 exact cardinality and strong power.
PUBLISHED_SIZE = 15582586090557143524934051605443136904729933830494234387625652511238161574916839372123149750083049477381054551299577047578167518160385837117810087560279395
PUBLISHED_DEGREE = 213
RELEASE_RATE = Fraction("5.295526035422003")


def reject(message):
    raise ValueError(message)


def mapping(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        reject("JSON object contains duplicate keys")
    return result


def scalar(data, key, minimum=1):
    value = data[key]
    if type(value) is str and re.fullmatch("[0-9]+", value):
        value = int(value)
    if type(value) is not int or value < minimum:
        reject(f"{key}: integer >= {minimum} required")
    return value


class Trie:
    def __init__(self):
        self.edges = {}

    def conflict(self, symbols, compatible):
        frontier = [self]
        for symbol in symbols:
            frontier = [child for branch in frontier for label, child in branch.edges.items()
                        if label in compatible[symbol]]
            if not frontier:
                return False
        return bool(frontier) and (bool(symbols) or bool(self.edges))

    def insert(self, symbols):
        branch = self
        for symbol in symbols:
            branch = branch.edges.setdefault(symbol, Trie())


def base_audit(n, length, declared, separated, near, context):
    labels = range(len(separated))
    if type(declared) is not list or len(declared) != len(labels):
        reject(f"{context}: expected one family per label")
    full = n**length
    tries = [Trie() for _ in labels]
    for label, ids in enumerate(declared):
        if type(ids) is not list:
            reject(f"{context}: invalid family {label}")
        for vertex in ids:
            if type(vertex) is not int or not 0 <= vertex < full:
                reject(f"{context}: invalid vertex {vertex!r}")
            word = tuple((vertex // n**axis) % n for axis in range(length))
            if any(tries[prior].conflict(word, near) for prior in labels
                   if prior == label or separated[label][prior]):
                reject(f"{context}: confusable placement of vertex {vertex} in family {label}")
            tries[label].insert(word)
    return tuple(len(family) for family in declared)


def compile_table(rows, alphabet, near, sep, name):
    if type(rows) is not list or len(rows) not in (1, len(alphabet)):
        reject(f"{name}: invalid table")
    normalized = []
    arity = None
    tries = [Trie() for _ in rows]
    for label, row in enumerate(rows):
        if type(row) is not list:
            reject(f"{name}: invalid row {label}")
        words = []
        for raw in row:
            if (type(raw) is not list or not raw
                    or any(type(letter) is not int or letter not in alphabet for letter in raw)):
                reject(f"{name}: invalid label word {raw!r}")
            word = tuple(raw)
            if arity is None:
                arity = len(word)
            if len(word) != arity:
                reject(f"{name}: unequal word lengths")
            if any(tries[prior].conflict(word, near) for prior in range(label+1)
                   if prior == label or (len(rows) == len(alphabet) and sep[label][prior])):
                reject(f"{name}: word {word} violates separation in output row {label}")
            tries[label].insert(word)
            words.append(word)
        normalized.append(Counter(words))
    return arity, normalized


def audit(data):
    n = scalar(data, "n")
    if n != 11:
        reject("release certificate must be for C11")
    length = scalar(data, "base_dimension")
    relation = data["sep"]
    if type(relation) is not list or not relation:
        reject("sep must be a nonempty matrix")
    labels = range(len(relation))
    for row in relation:
        if type(row) is not list or len(row) != len(labels) or set(map(type, row)) != {bool}:
            reject("sep must be a square Boolean matrix")
    if any(relation[i][i] for i in labels):
        reject("sep diagonal must be false")
    if any(relation[i][j] != relation[j][i] for i, j in combinations(labels, 2)):
        reject("sep must be symmetric")
    confusable = [frozenset(((i-1) % n, i, (i+1) % n)) for i in range(n)]
    inseparable = [{j for j in labels if not relation[i][j]} for i in labels]

    root = data["root"]
    if type(root) is not str or not root:
        reject("root must name a terminal node")
    base = data["bases"]
    tables = data["tables"]
    nodes = data["nodes"]
    if type(base) is not dict or not base or type(tables) is not dict or type(nodes) is not list:
        reject("expected objects for bases and tables and a list for nodes")
    if root in base:
        reject("root cannot name a base")
    counts = {name: base_audit(n, length, families, relation, confusable, name)
              for name, families in base.items()}
    dimensions = dict.fromkeys(counts, length)

    compiled = {rule: compile_table(rows, labels, inseparable, relation, rule)
                for rule, rows in tables.items()}
    for node in nodes:
        if type(node) is not dict:
            reject("node must be an object")
        name, rule, sources = node["name"], node["table"], node["children"]
        if type(name) is not str or not name or name in counts:
            reject(f"duplicate or invalid name {name!r}")
        if type(rule) is not str or rule not in tables:
            reject(f"{name}: unknown table")
        if type(sources) is not list or not sources or any(
            type(source) is not str or source not in counts or source == root for source in sources
        ):
            reject(f"{name}: missing earlier nonterminal children")
        rows = tables[rule]
        if type(rows) is not list or len(rows) != (1 if name == root else len(labels)):
            reject(f"{name}: incorrect output arity")
        arity, polynomials = compiled[rule]
        if arity is not None and arity != len(sources):
            reject(f"{name}: word length differs from number of children")
        result = []
        for polynomial in polynomials:
            total = 0
            for term, coefficient in polynomial.items():
                weight = coefficient
                for position, family in enumerate(term):
                    weight *= counts[sources[position]][family]
                total += weight
            result.append(total)
        counts[name] = result
        dimensions[name] = sum(dimensions[source] for source in sources)

    if root not in counts or len(counts[root]) != 1:
        reject("missing terminal node")
    size = scalar(data, "M")
    degree = scalar(data, "dimension")
    if (counts[root][0], dimensions[root]) != (size, degree):
        reject("claimed root size or dimension does not match computed values")
    previous_size = scalar(data, "incumbent_M")
    previous_degree = scalar(data, "incumbent_dimension")
    if (previous_degree, previous_size) != (PUBLISHED_DEGREE, PUBLISHED_SIZE):
        reject("incorrect published reference")
    rate = Fraction(scalar(data, "Lnum"), scalar(data, "Lden"))
    if rate != RELEASE_RATE:
        reject("incorrect pinned rational target")
    if rate**PUBLISHED_DEGREE <= PUBLISHED_SIZE:
        reject("pinned rational target does not strictly beat the published reference")
    common = gcd(degree, previous_degree)
    if pow(size, previous_degree // common) <= pow(previous_size, degree // common):
        reject("incumbent comparison failed")
    if rate**degree > size:
        reject("constructed root is below the pinned rational target")
    return degree, size


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=argparse.FileType("r", encoding="utf-8"))
    with parser.parse_args().certificate as source:
        try:
            degree, size = audit(json.load(source, object_pairs_hook=mapping))
        except (ValueError, TypeError, KeyError) as error:
            print(f"FAIL: {error}", file=sys.stderr)
            return 1
    print(f"PASS dimension={degree} M={size}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
