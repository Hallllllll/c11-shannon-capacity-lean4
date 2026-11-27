"""Check the exact Stage 3 reference records and explicit small witnesses."""

import argparse
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent


def read(name):
    return json.loads((HERE / name).read_bytes())


def check_record(record):
    num, den = (int(record["L"][key]) for key in ("num", "den"))
    dimension, count = record["d"], int(record["M"])
    assert num**dimension < count * den**dimension < (num + 1)**dimension
    print(f"C{record['n']} d={dimension}: strict 18-place bracket verified")


def check_code(words, n, dimension, count):
    code = set(words)
    assert len(words) == len(code) == count
    assert all(len(w) == dimension and all(0 <= i < n for i in w) for w in code)
    near = [((i - 1) % n, i, (i + 1) % n) for i in range(n)]
    for word in code:
        assert sum(neighbor in code for neighbor in product(*(near[i] for i in word))) == 1, word
    print(f"C{n} d={dimension}: {count} explicit words checked for independence")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--itty-words", type=Path, help="pinned Itty et al. C13 witness file")
    args = parser.parse_args()
    for line in (HERE / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split()
        assert sha256((HERE / name).read_bytes()).hexdigest() == digest
    inan = read("c13.json")
    c9 = read("c9.json")
    borovikov = read("c9-borovikov.json")
    for record in (inan, c9, borovikov):
        check_record(record)
    history = read("c13-history.json") + [inan]
    for a, b in zip(history, history[1:]):
        assert int(a["M"]) ** b["d"] < int(b["M"]) ** a["d"]
    assert int(c9["M"]) ** borovikov["d"] == int(borovikov["M"]) ** c9["d"]
    print("C13 lineage strictly increases; C9 roots are equal")

    cube = [((-2*y - 4*z) % 9, y, z) for y, z in product(range(9), repeat=2)]
    check_code(cube, 9, c9["d"], int(c9["M"]))
    coupled = [
        ((-2*y - 4*z - w) % 9, y, z, (-2*v - 4*w + z) % 9, v, w)
        for y, z, v, w in product(range(9), repeat=4)
    ]
    check_code(coupled, 9, borovikov["d"], int(borovikov["M"]))
    if args.itty_words:
        raw = args.itty_words.read_bytes()
        assert sha256(raw).hexdigest() == "c690a28132064acb5da0251de0c42471997fcf2cf9c221e1d046863f8cc6cdae"
        words = [tuple(map(int, re.findall(r"-?\d+", line))) for line in raw.decode().splitlines()]
        check_code(words, 13, 6, 62530)


if __name__ == "__main__":
    main()
