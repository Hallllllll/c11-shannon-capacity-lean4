#!/usr/bin/env python3
"""Audit C13 physical rows using the rank-four syndrome map and 729 offsets."""

import argparse
from collections import Counter
from functools import cache
from itertools import product
import json
from pathlib import Path
import re


ORDER = 13
FIBRE_SIZE = ORDER**2
SYNDROME_LIMIT = ORDER**4
PHYSICAL_LIMIT = ORDER**6


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digits(code, width):
    return tuple(code // ORDER**i % ORDER for i in range(width - 1, -1, -1))


def pack(word):
    value = 0
    for digit in word:
        value = value * ORDER + digit
    return value


def project(word):
    a, b, c, d, e, f = word
    return ((b - 2*a) % ORDER, (d + 2*c) % ORDER, e, (f - a) % ORDER)


def add(a, b):
    return tuple((x+y) % ORDER for x, y in zip(a, b, strict=True))


def subtract(a, b):
    return tuple((x-y) % ORDER for x, y in zip(a, b, strict=True))


@cache
def offsets():
    """One physical witness for each attainable nonzero syndrome offset."""
    result = {}
    for delta in product((-1, 0, 1), repeat=6):
        if any(delta):
            residue = tuple(x % ORDER for x in delta)
            image = project(residue)
            require(any(image), f"nonzero physical conflict in the kernel: {delta}")
            result[image] = delta
    return result


def lean_forbidden(source):
    masks = [int(x, 16) for x in re.findall(r"\(0x([a-fA-F0-9]+) : Nat\)\.testBit",
                                           source.split("def forbidden", 1)[1].split("theorem", 1)[0])]
    require(len(masks) == 3, "unexpected Lean forbidden mask encoding")
    r_mask, q_mask, pt_mask = masks
    result = {(p, q, r, t) for p, q, r, t in product(range(ORDER), repeat=4)
              if (p or q or r or t) and ((r_mask >> r) & (q_mask >> q) & (pt_mask >> (13*p+t)) & 1)}
    require(result == set(offsets()), "Lean forbidden set differs from physical offsets")
    return result


def fibre(s):
    p, q, r, t = digits(s, 4)
    return {pack((a, (p+2*a) % ORDER, c, (q-2*c) % ORDER, r, (t+a) % ORDER))
            for a, c in product(range(ORDER), repeat=2)}


def project_rows(physical, declared=None):
    require(set(physical) == {"R1", "Rf"}, "expected bases R1 and Rf")
    if declared is not None:
        require(set(declared) == set(physical), "compact and physical base names differ")
    result = {}
    for name, rows in physical.items():
        require(len(rows) == 85, f"{name}: wrong number of physical rows")
        result[name] = []
        for i, row in enumerate(rows):
            location = f"{name}[{i}]"
            require(all(type(x) is int and 0 <= x < PHYSICAL_LIMIT for x in row),
                    f"{location}: malformed physical ID")
            actual = set(row)
            require(len(actual) == len(row), f"{location}: duplicate physical ID")
            projected = Counter(pack(project(digits(x, 6))) for x in row)
            require(all(length == FIBRE_SIZE for length in projected.values()),
                    f"{location}: incomplete fibre")
            syndromes = sorted(projected)
            if declared is not None:
                expected = declared[name][i]
                require(type(expected) is list and all(type(s) is int for s in expected)
                        and sorted(expected) == syndromes, f"{location}: projected row differs")
            expanded = set().union(*(fibre(s) for s in syndromes))
            require(expanded == actual and len(expanded) == FIBRE_SIZE * len(syndromes),
                    f"{location}: physical reconstruction differs")
            result[name].append(syndromes)
        if declared is not None:
            require(len(declared[name]) == 85, f"{name}: wrong number of compact rows")
    return result


def check_geometry(rows, sep, forbidden):
    require(len(sep) == 85 and all(len(row) == 85 and all(type(x) is bool for x in row) for row in sep)
            and all(not sep[i][i] and all(sep[i][j] == sep[j][i] for j in range(i))
                    for i in range(85)), "invalid C13 separator")
    for name, family in rows.items():
        decoded = [[digits(s, 4) for s in row] for row in family]
        for i, row in enumerate(decoded):
            require(all(subtract(b, a) not in forbidden for a, b in product(row, repeat=2)),
                    f"{name}[{i}]: within-row offset")
            for j in range(i):
                if sep[i][j]:
                    require(all(a != b and subtract(b, a) not in forbidden
                                for a, b in product(row, decoded[j])),
                            f"{name}[{i},{j}]: required cross-row conflict")


def mutation(rows, sep, forbidden):
    """Replace one syndrome with another entire fibre at equal cardinality."""
    known = offsets()
    one_axis = []
    for axis in range(6):
        for step in (-1, 1):
            delta = tuple(step if j == axis else 0 for j in range(6))
            one_axis.append((project(tuple(x % ORDER for x in delta)), delta))
    deltas = [*one_axis, *known.items()]
    for name, family in rows.items():
        for label, row in enumerate(family):
            if len(row) < 2:
                continue
            members = [digits(s, 4) for s in row]
            other = [digits(s, 4) for j, values in enumerate(family) if sep[label][j] for s in values]
            for peer_index, peer in enumerate(members):
                for change, delta in deltas:
                    target = add(peer, change)
                    if target in members:
                        continue
                    hits = [i for i, s in enumerate(members) if subtract(target, s) in forbidden]
                    if peer_index not in hits or len(hits) > 2:
                        continue
                    if any(s == target or subtract(target, s) in forbidden
                           or subtract(s, target) in forbidden for s in other):
                        continue
                    ix = next((i for i in hits if i != peer_index), 1 if peer_index == 0 else 0)
                    p, q, r, t = peer
                    word = (0, p, 0, q, r, t)
                    adjacent = add(word, delta)
                    require(project(adjacent) == target and adjacent != word
                            and all(abs(x-y) in (0, 1, 12) for x,y in zip(word, adjacent)),
                            "invalid physical negative witness")
                    return {"base": name, "family": label, "index": ix, "old": row[ix],
                            "new": pack(target), "peer": pack(peer), "peer_physical": pack(word),
                            "new_physical": pack(adjacent), "peer_word": word, "new_word": adjacent,
                            "physical_row_size": len(row)*FIBRE_SIZE}
    raise ValueError("no isolated equal-cardinality syndrome mutation was found")


def compare(physical, compact=None):
    require((int(physical["n"]), int(physical["base_dimension"])) == (13, 6),
            "expected physical C13^6 input")
    if compact is not None:
        for key in ("n", "base_dimension", "sep", "tables", "nodes", "root"):
            require(physical[key] == compact[key], f"physical and compact documents disagree on {key}")
        require(int(physical["M"]) == int(compact["M"]), "physical and compact counts differ")
    rows = project_rows(physical["bases"], compact["base_syndromes"] if compact else None)
    forbidden = offsets()
    check_geometry(rows, physical["sep"], forbidden)
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("physical", type=Path)
    parser.add_argument("--compact", type=Path)
    args = parser.parse_args()
    physical = json.loads(args.physical.read_bytes())
    compact = json.loads(args.compact.read_bytes()) if args.compact else None
    rows = compare(physical, compact)
    print(json.dumps({
        "offset_images": len(offsets()),
        "bases": {k: {"labels": len(v), "fibre_occurrences": sum(map(len, v)),
                      "physical_occurrences": FIBRE_SIZE * sum(map(len, v))} for k, v in rows.items()},
        "negative_candidate": mutation(rows, physical["sep"], offsets()),
    }, indent=2))
