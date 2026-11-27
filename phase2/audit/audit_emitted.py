#!/usr/bin/env python3
"""Independently read emitted Lean data and replay its substitution DAG."""

import argparse
import ast
from collections import Counter
from itertools import combinations, product
import json
from math import prod
from pathlib import Path
import re

from negative_replay import digest, only, require, vertex_word


def parse_literal(source):
    return ast.literal_eval(re.sub(r"\b(true|false)\b", lambda m: m[1].title(), source))


def unfold(tree, depth, alphabet):
    if depth == 0:
        require(type(tree) is bool, "expected a trie leaf")
        return [()] if tree else []
    require(type(tree) is list, "expected trie branches")
    letters = [letter for letter, _ in tree]
    require(len(letters) == len(set(letters))
            and all(type(a) is int and 0 <= a < alphabet for a in letters),
            "duplicate or out-of-range trie branches")
    return [(a, *suffix) for a, subtree in tree for suffix in unfold(subtree, depth - 1, alphabet)]


def read_tables(project, alphabet, schedule):
    modules = re.findall(r"^import (CodeTables\.Part\d+)$", schedule, re.MULTILINE)
    require(len(modules) == len(set(modules)), "duplicate imported table module")
    paths = {project / (module.replace(".", "/") + ".lean") for module in modules}
    require(paths == set((project / "CodeTables").glob("*.lean")), "table import coverage differs")
    tables = {}
    for path in sorted(paths):
        text = path.read_text()
        header = only(r"^def (t\d+) : (?:List \(A × Row A (\d+)\)|Row A (\d+)) := (\[[\s\S]*?\])\n+"
                      r"theorem ok_\1 : (sparseOK|rowOK) sep \1 = true := by decide$", text)
        name, internal, terminal, literal, checker = header.groups()
        require(checker == ("sparseOK" if internal else "rowOK"), f"wrong checker for {name}")
        arity = int(internal or terminal)
        require(name not in tables, f"duplicate table {name}")
        if internal:
            entries = parse_literal(literal)
            parents = [label for label, _ in entries]
            require(len(parents) == len(set(parents)) and all(0 <= x < alphabet for x in parents),
                    f"invalid parent labels in {name}")
            by_label = dict(entries)
            rows = [unfold(by_label.get(i, []), arity, alphabet) for i in range(alphabet)]
        else:
            prefixes = {symbol: parse_literal(body) for symbol, q, body in re.findall(
                rf"^private def ({name}prefix\d+) : Row A (\d+) := (.+)$", text, re.MULTILINE)
                if int(q) == arity - 1}
            symbols = re.findall(rf"\b{name}prefix\d+\b", literal)
            require(set(symbols) == set(prefixes), f"mismatched prefixes in {name}")
            expanded = re.sub(rf"\b{name}prefix\d+\b", lambda m: repr(prefixes[m[0]]), literal)
            rows = [unfold(parse_literal(expanded), arity, alphabet)]
        tables[name] = arity, rows
    return tables


def separated_pair(x, y, sep):
    return any(sep[a][b] for a, b in zip(x, y, strict=True))


def check_rows(rows, sep, apart, name):
    for i, row in enumerate(rows):
        require(all(apart(x, y) for x, y in combinations(row, 2)), f"{name}: within-row conflict")
        for j in range(i):
            if sep[i][j]:
                require(all(apart(x, y) for x, y in product(row, rows[j])),
                        f"{name}: conflict across required rows {i}, {j}")


def vector(source):
    return re.findall(r"(?:Fin\.cases |fun _ => )([\w.]+)", source)


def read_c11_bases(project, cert, data):
    n, width = int(cert["n"]), int(cert["base_dimension"])
    require((n, width) == (11, 3), "this base reader expects C11 three-coordinate bases")
    sep = cert["sep"]
    k = len(sep)
    base_rows = re.findall(r"^private def rowData\d* : Array \(List Nat\) := #(\[[\[\]\d,\s]+\])",
                           data, re.MULTILINE)
    base_weights = re.findall(r"^private def weightData : Array Nat := #(\[[\d\s,]+\])", data, re.MULTILINE)
    names = sorted(cert["bases"])
    require(len(names) == len(base_rows) == len(base_weights), "base coverage mismatch")
    states = {}
    for ordinal, name in enumerate(names):
        ids = cert["bases"][name]
        counts = list(map(len, ids))
        require(parse_literal(base_rows[ordinal]) == ids and len(ids) == k
                and parse_literal(base_weights[ordinal]) == counts, f"base literal mismatch in {name}")
        require(all(type(v) is int and 0 <= v < n**width for row in ids for v in row), "base ID out of range")
        words = [[vertex_word(v, n, width) for v in row] for row in ids]
        check_rows(words, sep, lambda x, y: any(1 < abs(a - b) < n - 1 for a, b in zip(x, y)), name)
        states[name] = width, counts, f"bv{ordinal}", (f"Base{ordinal}.weights" if ordinal else "weights")
    return states


def audit(project, read_bases=read_c11_bases, cert_relative="certificates/c11.json",
          labels_relative="Data.lean"):
    cert_path = project / cert_relative
    for line in (project / "sources.sha256").read_text().splitlines():
        expected, filename = line.split(maxsplit=1)
        require(digest(project / filename) == expected, f"source digest mismatch: {filename}")
    if (project / "certificate.json").exists():
        require(digest(project / "certificate.json") == digest(cert_path), "certificate copies differ")
    cert = json.loads(cert_path.read_bytes())
    reference = json.loads((project / "certificates/incumbent.json").read_bytes())
    n = int(cert["n"])
    sep = cert["sep"]
    k = len(sep)
    require(k > 0 and all(len(row) == k and all(type(s) is bool for s in row) for row in sep)
            and all(not sep[i][i] and all(sep[i][j] == sep[j][i] for j in range(i))
                    for i in range(k)), "invalid separator")
    data = (project / "Data.lean").read_text()
    labels = data if labels_relative == "Data.lean" else (project / labels_relative).read_text()
    require(int(only(r"^abbrev A := Fin (\d+)$", labels)[1]) == k, "Lean alphabet mismatch")
    masks = parse_literal(only(r"^private def sepMasks : Array Nat := #(\[[\d\s,]+\])", labels)[1])
    require(masks == [sum(2**j for j, bit in enumerate(row) if bit) for row in sep],
            "Lean separation matrix differs")
    states = read_bases(project, cert, data)
    base_count = len(states)
    schedule = (project / "Schedule.lean").read_text()
    tables = read_tables(project, k, schedule)
    seen_tables = set()
    for i, node in enumerate(cert["nodes"]):
        name = node["name"]
        kids = [states[child] for child in node["children"]]
        require(name not in states and kids, "non-topological DAG or empty child list")
        vectors = [(f"e{i}", "ℕ", 0), (f"W{i}", "A → ℕ", 3)]
        for definition, result, slot in vectors:
            record = only(rf"^private def {definition} : Fin (\d+) → {result} := (.+)$", schedule)
            require(int(record[1]) == len(kids)
                    and vector(record[2]) == [str(kid[slot]) for kid in kids],
                    f"Lean vector {definition} mismatch")
        children = only(rf"^private def ch{i} : .* :=\n\s+([^\n]+)$", schedule)
        require(vector(children[1]) == [kid[2] for kid in kids],
                "Lean child blocks differ")
        dim = sum(kid[0] for kid in kids)
        if name == cert["root"]:
            table = only(rf"^  Block\.finish e{i} W{i} ch{i} (t\d+) ok_\1 M countFinal$", schedule)[1]
            only(rf"^private theorem countFinal : rowWeight {table} W{i} = M := by decide$", schedule)
        else:
            join = only(rf"^private def b{i} : Block {n} sep (\d+) w{i} :=\n"
                        rf"  Block\.join e{i} W{i} ch{i} (t\d+) ok_\2 w{i} count{i}$", schedule)
            require(int(join[1]) == dim, "Lean child dimension differs")
            table = join[2]
        arity, rows = tables[table]
        declared = [list(map(tuple, row)) for row in cert["tables"][node["table"]]]
        require(arity == len(kids) and list(map(Counter, rows)) == list(map(Counter, declared)),
                f"emitted words disagree at {name} / {table}")
        check_rows(rows, sep, lambda x, y: separated_pair(x, y, sep), table)
        counts = [sum(prod(kid[1][letter] for kid, letter in zip(kids, word, strict=True))
                      for word in row) for row in rows]
        if name != cert["root"]:
            encoded = only(rf"^private def wt{i} : Array ℕ := #(\[[\d,\s]+\])$", schedule)
            require(parse_literal(encoded[1]) == counts, f"Lean weights differ at {name}")
        else:
            terminal_words = len(rows[0])
        states[name] = dim, counts, f"b{i}", f"w{i}"
        seen_tables.add(table)
    require(seen_tables == tables.keys(), "unused imported tables")
    d, (count,), _, _ = states[cert["root"]]
    require((d, count) == (int(cert.get("d", cert.get("dimension"))), int(cert["M"])),
            "root arithmetic mismatch")
    require(int(only(r"^def M : ℕ := (\d+)$", schedule)[1]) == count
            and int(only(rf"^theorem independence : M ≤ alpha {n} (\d+) :=$", schedule)[1]) == d,
            "Lean independence statement mismatch")

    main = (project / "Main.lean").read_text()
    old_d = int(reference.get("d", reference.get("dimension")))
    old_count = int(reference["M"])
    rational = cert.get("L")
    a, b = ((int(rational["num"]), int(rational["den"])) if isinstance(rational, dict)
            else (int(cert["Lnum"]), int(cert["Lden"])))
    require(old_count * b**old_d < a**old_d and a**d <= count * b**d
            and count**old_d > old_count**d, "exact bound does not establish a strict gain")
    for field, value in {"incumbent": old_count, "incumbentDimension": old_d, "num": a, "den": b}.items():
        require(int(only(rf"^def {field} : ℕ := (\d+)$", main)[1]) == value, f"Lean {field} mismatch")
    require(re.search(rf"^theorem exists_code : ∃ s, \(Power {n} {d}\)\.IsNIndepSet {count} s := by$",
                      main, re.MULTILINE), "existence theorem has wrong graph or cardinality")
    statement = only(r"^theorem (?:record_bound|comparison_bound) :\s+([\s\S]*?) := by$", main)[1]
    left = f"({old_count} : ℝ) ^ (1 / ({old_d} : ℝ))"
    ratio = f"({a} : ℝ) / {b}"
    candidate = f"({count} : ℝ) ^ (1 / ({d} : ℝ))"
    rel = "<" if a**d < count * b**d else "="
    require(" ".join(statement.split()) ==
            f"{left} < {ratio} ∧ {ratio} {rel} {candidate} ∧ {candidate} ≤ theta {n}",
            "record theorem endpoints differ from the certificate")
    return {"alphabet": k, "bases": base_count, "nodes": len(cert["nodes"]), "tables": len(tables),
            "terminal_words": terminal_words,
            "dimension": d, "M": str(count), "separator": f"{a}/{b}",
            "certificate_sha256": digest(cert_path)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path)
    args = parser.parse_args()
    print(json.dumps(audit(args.project), indent=2))
