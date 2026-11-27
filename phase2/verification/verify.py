"""Verify typed substitutions with base coordinate bitsets and table pair checks."""

import argparse
import hashlib
import json
from math import gcd, prod
from pathlib import Path
import re
import sys

DEFAULT_BASELINE_SHA256 = "71201abbab72ada24524b509c9dba658867b9e871866c45998210d40e11aaf90"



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


def verify_structure(data):
    n = positive(data["n"], "n")
    width = positive(data["base_dimension"], "base_dimension")
    require(n >= 3, "n must be at least 3")
    sep = data["sep"]
    require(isinstance(sep, list) and sep, "sep must be a nonempty square Boolean matrix")
    alphabet = len(sep)
    if "L" in data and not isinstance(data["L"], dict):
        require(positive(data["L"], "L") == alphabet, "label count does not match sep")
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
    declared_dimension = positive(data.get("d", data.get("dimension")), "d")
    require(dimension == declared_dimension, "root dimension mismatch")
    if "dimension" in data:
        require(positive(data["dimension"], "dimension") == dimension, "dimension alias mismatch")
    return n, dimension, count


def read_json(raw):
    return json.loads(raw, object_pairs_hook=unique_object)


def load_baseline(path, expected_digest):
    raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == expected_digest, "baseline SHA-256 mismatch")
    record = read_json(raw)
    return tuple(positive(record[key], key) for key in ("n", "d", "M"))


def verify_target(data, result, baseline):
    n, dimension, count = result
    old_n, old_d, old_count = baseline
    require(n == old_n, "baseline is for a different cycle")
    rational = data.get("L")
    if isinstance(rational, dict):
        numerator = positive(rational["num"], "L.num")
        denominator = positive(rational["den"], "L.den")
        if "Lnum" in data or "Lden" in data:
            require(positive(data["Lnum"], "Lnum") * denominator ==
                    numerator * positive(data["Lden"], "Lden"), "rational alias mismatch")
    else:
        numerator = positive(data["Lnum"], "Lnum")
        denominator = positive(data["Lden"], "Lden")
    common = gcd(dimension, old_d)
    require(count ** (old_d // common) > old_count ** (dimension // common),
            "constructed root does not beat baseline")
    require(numerator**old_d > old_count * denominator**old_d,
            "rational does not strictly beat baseline root")
    require(numerator**dimension <= count * denominator**dimension,
            "rational exceeds constructed root")


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--baseline-sha256")
    args = parser.parse_args()
    if (args.baseline is None) != (args.baseline_sha256 is None):
        parser.error("--baseline and --baseline-sha256 must be supplied together")
    path = args.baseline or Path(__file__).with_name("baseline-v1.0.0.json")
    digest = args.baseline_sha256 or DEFAULT_BASELINE_SHA256
    try:
        baseline = load_baseline(path, digest)
        data = read_json(args.certificate.read_bytes())
        result = verify_structure(data)
        verify_target(data, result, baseline)
        n, dimension, count = result
    except (OSError, ValueError, TypeError, KeyError) as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1
    print(f"PASS n={n} d={dimension} M={count}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
