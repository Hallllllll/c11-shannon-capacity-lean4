"""Verify a weighted substitution certificate with coordinate bitsets.

Separation is symmetric and irreflexive. A table contains one list of label
words per output family. The root table has one output family. IDs encode
base-n coordinates least significant first. Large scalar integers can be
JSON integers or unsigned decimal strings. The C11 release anchors the
incumbent and target independently of the certificate.
"""

import argparse
import json
from math import prod
from pathlib import Path
import re
import sys


# Protti v0.5.0, ShannonBounds/C11R10D213.lean, literal N.
INCUMBENT_M = int(
    "155825860905571435249340516054431369047299338304942343876256525112381615"
    "74916839372123149750083049477381054551299577047578167518160385837117810087560279395"
)
INCUMBENT_DIMENSION = 213
TARGET_NUMERATOR = 5295526035422003
TARGET_DENOMINATOR = 10**15


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_object(pairs):
    result = {}
    for name, value in pairs:
        require(name not in result, f"duplicate JSON key: {name}")
        result[name] = value
    return result


def positive(value, name):
    if isinstance(value, str) and re.fullmatch(r"[0-9]+", value):
        value = int(value)
    require(type(value) is int and value > 0, f"{name}: expected a positive integer")
    return value


def base_counts(families, n, width, sep, name):
    alphabet = len(sep)
    require(isinstance(families, list) and len(families) == alphabet,
            f"{name}: expected {alphabet} base families")
    words = []
    family_masks = []
    limit = n**width
    for label, ids in enumerate(families):
        require(isinstance(ids, list) and all(type(v) is int and 0 <= v < limit for v in ids),
                f"{name}[{label}]: invalid vertex ID")
        require(len(set(ids)) == len(ids), f"{name}[{label}]: duplicate vertex ID")
        family_masks.append(((1 << len(ids)) - 1) << len(words))
        for vertex in ids:
            coordinates = []
            remaining = vertex
            for _ in range(width):
                remaining, digit = divmod(remaining, n)
                coordinates.append(digit)
            words.append((label, vertex, coordinates))

    buckets = [dict() for _ in range(width)]
    for index, (_, _, coordinates) in enumerate(words):
        for axis, digit in enumerate(coordinates):
            buckets[axis][digit] = buckets[axis].get(digit, 0) | (1 << index)
    near = [
        {digit: axis.get((digit - 1) % n, 0) | bits | axis.get((digit + 1) % n, 0)
         for digit, bits in axis.items()}
        for axis in buckets
    ]
    checked_masks = [
        family_masks[label] | sum(mask for other, mask in enumerate(family_masks) if sep[label][other])
        for label in range(alphabet)
    ]
    for index, (label, vertex, coordinates) in enumerate(words):
        conflicts = checked_masks[label] ^ (1 << index)
        for axis, digit in enumerate(coordinates):
            conflicts &= near[axis][digit]
            if not conflicts:
                break
        if conflicts:
            other_label, other_vertex, _ = words[(conflicts & -conflicts).bit_length() - 1]
            raise ValueError(f"{name}: confusable vertices {vertex} and {other_vertex} "
                             f"in families {label} and {other_label}")
    return tuple(map(len, families))


def verify(data):
    n = positive(data["n"], "n")
    width = positive(data["base_dimension"], "base_dimension")
    require(n == 11, "release certificate must be for C11")
    sep = data["sep"]
    require(isinstance(sep, list) and sep, "sep must be a nonempty square Boolean matrix")
    alphabet = len(sep)
    require(all(isinstance(row, list) and len(row) == alphabet
                and all(type(entry) is bool for entry in row) for row in sep),
            "sep must be a square Boolean matrix")
    require(all(not sep[i][i] and all(sep[i][j] == sep[j][i] for j in range(i))
                for i in range(alphabet)), "sep must be symmetric and irreflexive")

    root = data["root"]
    require(type(root) is str and root, "root must be a node name")
    require(isinstance(data["bases"], dict) and data["bases"], "bases must be a nonempty object")
    state = {name: (width, base_counts(families, n, width, sep, name))
             for name, families in data["bases"].items()}
    tables = data["tables"]
    require(isinstance(tables, dict), "tables must be an object")
    table_words = {}
    for name, rows in tables.items():
        require(isinstance(rows, list) and len(rows) in (1, alphabet),
                f"{name}: expected one terminal row or one row per family")
        words = []
        for label, row in enumerate(rows):
            require(isinstance(row, list), f"{name}[{label}]: expected a list of words")
            for word in row:
                require(isinstance(word, list) and word
                        and all(type(i) is int and 0 <= i < alphabet for i in word),
                        f"{name}[{label}]: invalid alphabet word")
                words.append((label, word))
        require(len({len(word) for _, word in words}) <= 1, f"{name}: inconsistent word lengths")
        for pos, (label, word) in enumerate(words):
            for prior_pos in range(pos):
                other, prior = words[prior_pos]
                if (label == other or sep[label][other]) and not any(
                    sep[a][b] for a, b in zip(word, prior)
                ):
                    raise ValueError(
                        f"{name}: unseparated words {word} and {prior} in rows {label} and {other}"
                    )
        table_words[name] = len(words[0][1]) if words else None

    require(isinstance(data["nodes"], list), "nodes must be a topological list")
    for node in data["nodes"]:
        require(isinstance(node, dict), "node must be an object")
        name, table, children = (node[key] for key in ("name", "table", "children"))
        require(type(name) is str and name and name not in state, f"duplicate or invalid node: {name}")
        require(type(table) is str and table in tables, f"{name}: unknown table")
        require(isinstance(children, list) and children
                and all(type(child) is str and child in state and child != root for child in children),
                f"{name}: children must be earlier nonterminal nodes or bases")
        rows = tables[table]
        require(len(rows) == (1 if name == root else alphabet),
                f"{name}: wrong number of output rows")
        require(table_words[table] in (None, len(children)), f"{name}: word length does not match arity")
        child_states = [state[child] for child in children]
        dimension = sum(d for d, _ in child_states)
        weights = [weights for _, weights in child_states]
        counts = tuple(sum(prod(w[a] for w, a in zip(weights, word)) for word in row)
                       for row in rows)
        state[name] = dimension, counts

    require(root in state and root not in data["bases"], "root must be a terminal node")
    dimension, (count,) = state[root]
    require(count == positive(data["M"], "M"), "root cardinality mismatch")
    require(dimension == positive(data["dimension"], "dimension"), "root dimension mismatch")
    incumbent = positive(data["incumbent_M"], "incumbent_M")
    incumbent_dimension = positive(data["incumbent_dimension"], "incumbent_dimension")
    numerator = positive(data["Lnum"], "Lnum")
    denominator = positive(data["Lden"], "Lden")
    require((incumbent, incumbent_dimension) == (INCUMBENT_M, INCUMBENT_DIMENSION),
            "incumbent does not match the published Protti R10 certificate")
    require(numerator * TARGET_DENOMINATOR == TARGET_NUMERATOR * denominator,
            "rational target does not match the pinned release target")
    require(numerator**incumbent_dimension > incumbent * denominator**incumbent_dimension,
            "rational target does not strictly beat the published incumbent")
    require(count**incumbent_dimension > incumbent**dimension, "root does not strictly beat incumbent")
    require(count * denominator**dimension >= numerator**dimension,
            "root is below the pinned rational target")
    return dimension, count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    try:
        data = json.loads(args.certificate.read_text(encoding="utf-8"), object_pairs_hook=unique_object)
        dimension, count = verify(data)
    except (OSError, ValueError, KeyError, TypeError) as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1
    print(f"PASS dimension={dimension} M={count}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
