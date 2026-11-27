#!/usr/bin/env python3
"""Generate an isolated Lean project from a C11 substitution certificate."""
import argparse
from dataclasses import dataclass
import hashlib
import json
from math import prod
from pathlib import Path
import re
import sys
import tempfile

HERE = Path(__file__).resolve().parent
DEFAULT_SOURCE = HERE.parent / "baseline" / "release-v1.0.0"
RELEASE = (15582599747725938556497387007339123693403494682504054348610751383542277727755627434157080590458611172608390494998068584563458916101473230372692587835786446, 213)
HEADER = """namespace OddCycle.Certificate

open CheckedTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

"""
END = "\nend OddCycle.Certificate\n"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"duplicate JSON key {key!r}")
        result[key] = value
    return result


def read_object(path):
    raw = path.read_bytes()
    obj = json.loads(raw, object_pairs_hook=unique)
    require(isinstance(obj, dict), f"{path} must contain a JSON object")
    return obj, raw


def positive(value, label):
    if isinstance(value, str) and re.fullmatch("[0-9]+", value):
        value = int(value)
    require(type(value) is int and value > 0, f"{label} must be a positive integer")
    return value


def root_pair(obj):
    if "n" in obj:
        require(positive(obj["n"], "n") == 11, "expected C11")
    degree = positive(obj["d"] if "d" in obj else obj["dimension"], "dimension")
    if "dimension" in obj:
        require(positive(obj["dimension"], "dimension") == degree, "dimension aliases disagree")
    return positive(obj["M"], "M"), degree


def target_ratio(cert, explicit):
    choices = []
    if isinstance(cert.get("L"), dict):
        choices.append((positive(cert["L"]["num"], "L.num"), positive(cert["L"]["den"], "L.den")))
    if "Lnum" in cert or "Lden" in cert:
        choices.append((positive(cert["Lnum"], "Lnum"), positive(cert["Lden"], "Lden")))
    if explicit:
        parts = explicit.split("/")
        require(len(parts) == 2, "--rational requires P/Q")
        choices.append(tuple(positive(x, "--rational") for x in parts))
    require(choices, "supply L.num/L.den, Lnum/Lden, or --rational P/Q")
    p, q = choices[0]
    require(all(p * den == num * q for num, den in choices), "rational inputs disagree")
    return p, q


def inputs(args):
    require(not args.certificate.samefile(args.baseline), "supply a separate baseline file")
    cert, cert_bytes = read_object(args.certificate)
    baseline, baseline_bytes = read_object(args.baseline)
    if args.baseline_sha256:
        require(hashlib.sha256(baseline_bytes).hexdigest() == args.baseline_sha256, "baseline SHA-256 mismatch")
    incumbent, degree = root_pair(baseline)
    if not args.supplied_baseline:
        require((incumbent, degree) == RELEASE, "Stage 1 requires the exact v1.0.0 M and dimension")
    count, dim = root_pair(cert)
    require(positive(cert["n"], "n") == 11 and positive(cert["base_dimension"], "base_dimension") == 3,
            "expected C11 with three-coordinate bases")
    p, q = target_ratio(cert, args.rational)
    require(incumbent * q**degree < p**degree, "rational must strictly exceed the incumbent root")
    target, bound = p**dim, count * q**dim
    require(target <= bound, "rational exceeds candidate root")
    strict = target < bound
    literals = dict(I=incumbent, E=degree, M=count, D=dim, P=p, Q=q,
                    REL="<" if strict else "=", LEMMA="ratio_lt_root" if strict else "ratio_eq_root",
                    THEOREM="comparison_bound" if args.supplied_baseline else "record_bound")
    return cert, cert_bytes, baseline_bytes, literals


def pinned_sources(source):
    files = {}
    for line in (HERE / "predecessor.sha256").read_text().splitlines():
        digest, name = line.split()
        data = (source / name).read_bytes()
        require(hashlib.sha256(data).hexdigest() == digest, f"unexpected predecessor content: {name}")
        files[name] = data
    return files


def write(dest, name, data):
    path = dest / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data if isinstance(data, bytes) else data.encode("utf-8"))


def numbers(xs):
    return ", ".join(map(str, xs))


@dataclass
class Block:
    dim: int
    sizes: list
    weights: str
    block: str


def data_module(cert, template):
    sep = cert["sep"]
    require(isinstance(sep, list) and sep, "sep must be a nonempty matrix")
    alphabet = len(sep)
    if "L" in cert and not isinstance(cert["L"], dict):
        require(positive(cert["L"], "L") == alphabet, "alphabet declaration disagrees with sep")
    require(all(isinstance(r, list) and len(r) == alphabet and all(type(x) is bool for x in r)
                for r in sep), "sep must be a square Boolean matrix")
    require(all(not sep[i][i] and all(sep[i][j] == sep[j][i] for j in range(i))
                for i in range(alphabet)), "sep must be symmetric and irreflexive")
    masks = [sum(1 << j for j, bit in enumerate(row) if bit) for row in sep]
    prefix, families = template.split("private def rowData", 1)
    prefix = re.sub(r"abbrev A := Fin [0-9]+", f"abbrev A := Fin {alphabet}", prefix, count=1)
    prefix = re.sub(r"(sepMasks : Array Nat := #\[).*?\n\]", r"\g<1>\n  " + numbers(masks) + "\n]",
                    prefix, count=1, flags=re.S)
    family_template = ("private def rowData" + families).removesuffix(END)
    # Allow large candidate rows to use as much reduction fuel as the replay supplies.
    family_template = family_template.replace("maxHeartbeats 10000000", "maxHeartbeats 0")
    blocks, sections, base_defs = {}, [prefix], []
    bases = cert["bases"]
    require(isinstance(bases, dict) and bases, "expected named bases")
    for ordinal, name in enumerate(sorted(bases)):
        rows = bases[name]
        require(name and isinstance(rows, list) and len(rows) == alphabet, "base family count disagrees with sep")
        for i, row in enumerate(rows):
            require(isinstance(row, list) and all(type(v) is int and 0 <= v < 1331 for v in row)
                    and len(set(row)) == len(row), f"invalid or duplicate vertex in {name!r}[{i}]")
        sizes = list(map(len, rows))
        literal = ",\n  ".join("[" + numbers(row) + "]" for row in rows)
        body = re.sub(r"(rowData : Array \(List Nat\) := #\[).*?\n\]",
                      r"\g<1>\n  " + literal + "\n]", family_template, count=1, flags=re.S)
        body = re.sub(r"(weightData : Array Nat := #\[).*?\n\]",
                      r"\g<1>\n  " + numbers(sizes) + "\n]", body, count=1, flags=re.S)
        namespace = f"Base{ordinal}"
        qualifier = f"{namespace}." if ordinal else ""
        sections.append(f"namespace {namespace}\n\n{body}\nend {namespace}\n" if ordinal else body)
        block = Block(3, sizes, qualifier + "weights", f"bv{ordinal}")
        blocks[name] = block
        base_defs.append(f"def {block.block} : Block 11 sep 3 {block.weights} := "
                         f"⟨{qualifier}base, {qualifier}base_weights⟩\n")
    return "\n".join(sections) + END, blocks, base_defs


def validate_tables(tables, alphabet):
    require(isinstance(tables, dict), "tables must be an object")
    arities = {}
    for key, rows in tables.items():
        require(isinstance(rows, list) and len(rows) in (1, alphabet), f"wrong row count in table {key!r}")
        arity = None
        for row in rows:
            require(isinstance(row, list), f"invalid row in table {key!r}")
            seen = set()
            for word in row:
                require(isinstance(word, list) and word and
                        all(type(x) is int and 0 <= x < alphabet for x in word), f"invalid word in {key!r}")
                if arity is None:
                    arity = len(word)
                require(len(word) == arity and tuple(word) not in seen, f"arity mismatch or duplicate in {key!r}")
                seen.add(tuple(word))
        arities[key] = arity
    return arities


def table_module(tid, rows, arity, terminal, trie):
    if not terminal:
        entries = ",\n  ".join(f"({i}, {trie(row)})" for i, row in enumerate(rows) if row)
        return (f"def {tid} : List (A × Row A {arity}) := [\n  {entries}\n]\n\n"
                f"theorem ok_{tid} : sparseOK sep {tid} = true := by decide\n")
    groups = {}
    for head, *tail in rows[0]:
        groups.setdefault(head, []).append(tail)
    parts, branches = [], []
    for head, suffixes in sorted(groups.items()):
        name = f"{tid}prefix{head}"
        parts.append(f"private def {name} : Row A {arity - 1} := {trie(suffixes)}")
        branches.append(f"({head}, {name})")
    parts += [f"def {tid} : Row A {arity} := [{', '.join(branches)}]",
              f"theorem ok_{tid} : rowOK sep {tid} = true := by decide"]
    return "\n\n".join(parts) + "\n"


def schedule(dest, cert, blocks, defs, helpers):
    tables, root, nodes = cert["tables"], cert["root"], cert["nodes"]
    require(isinstance(root, str) and root and root not in blocks and isinstance(nodes, list),
            "invalid root or node list")
    alphabet = len(cert["sep"])
    arities = validate_tables(tables, alphabet)
    imports, table_ids = [], {}
    vector = helpers["vector"]
    for i, node in enumerate(nodes):
        name, children, key = node["name"], node["children"], node["table"]
        require(isinstance(name, str) and name and name not in blocks, f"duplicate or invalid node {name!r}")
        require(isinstance(children, list) and children and
                all(isinstance(c, str) and c != root and c in blocks for c in children),
                f"unknown, terminal, or out-of-order child of {name!r}")
        require(isinstance(key, str) and key in tables, f"unknown table for {name!r}")
        kids = [blocks[c] for c in children]
        rows, arity, terminal = tables[key], len(kids), name == root
        require(len(rows) == (1 if terminal else alphabet) and arities[key] in (None, arity),
                f"table shape disagrees with node {name!r}")
        # The predecessor's trie and Fin.cases printers recurse by arity.
        sys.setrecursionlimit(max(sys.getrecursionlimit(), 4 * arity + 100))
        table_key = (key, arity, terminal)
        if table_key not in table_ids:
            tid = f"t{i}"
            table_ids[table_key] = tid
            mod = f"Part{i + 1}"
            imports.append("import CodeTables." + mod)
            decl = table_module(tid, rows, arity, terminal, helpers["trie"])
            write(dest, f"CodeTables/{mod}.lean", "import Data\nimport CheckedTable\n\n" + HEADER + decl + END)
        tid = table_ids[table_key]
        dim = sum(k.dim for k in kids)
        sizes = [sum(prod(k.sizes[a] for k, a in zip(kids, word)) for word in row) for row in rows]
        defs += [f"private def e{i} : Fin {arity} → ℕ := {vector([str(k.dim) for k in kids])}",
                 f"private def W{i} : Fin {arity} → A → ℕ := {vector([k.weights for k in kids])}",
                 f"private def ch{i} : (j : Fin {arity}) → Block 11 sep (e{i} j) (W{i} j) :=\n"
                 f"  {vector([k.block for k in kids])}"]
        if terminal:
            require((sizes[0], dim) == root_pair(cert), "recomputed root M or dimension disagrees with certificate")
            defs += [f"def M : ℕ := {sizes[0]}",
                     f"private theorem countFinal : rowWeight {tid} W{i} = M := by decide",
                     f"theorem independence : M ≤ alpha 11 {dim} :=\n"
                     f"  Block.finish e{i} W{i} ch{i} {tid} ok_{tid} M countFinal\n"]
        else:
            defs += [f"private def wt{i} : Array ℕ := #[{numbers(sizes)}]",
                     f"private def w{i} (a : A) : ℕ := wt{i}[a.val]?.getD 0",
                     f"private theorem count{i} : ∀ a, rowWeight (lookupRow {tid} a) W{i} = w{i} a := by decide",
                     f"private def b{i} : Block 11 sep {dim} w{i} :=\n"
                     f"  Block.join e{i} W{i} ch{i} {tid} ok_{tid} w{i} count{i}\n"]
        blocks[name] = Block(dim, sizes, f"w{i}", f"b{i}")
    require(root in blocks, "missing terminal node")
    write(dest, "Schedule.lean", "import Composition\n" + "\n".join(imports) + "\n\n" +
          HEADER + "\n".join(defs) + END)


def generate(args):
    dest = args.out
    require(not dest.exists() and not dest.is_symlink(), "output path must be new")
    cert, cert_bytes, baseline_bytes, literals = inputs(args)
    sources = pinned_sources(args.predecessor)
    # Execute only the hash-pinned predecessor helper bytes, without importing
    # the source directory or writing a __pycache__ into the predecessor.
    helpers = {"__name__": "predecessor_emitter"}
    exec(compile(sources.pop("lifting/emit_tables.py"), "lifting/emit_tables.py", "exec"), helpers)
    data, blocks, defs = data_module(cert, sources.pop("Data.lean").decode())
    main = re.sub(r"@([A-Z]+)@", lambda m: str(literals[m[1]]), (HERE / "Main.lean.in").read_text())
    dest.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".c11-generate-", dir=dest.parent) as temp:
        stage = Path(temp) / "project"
        for name, content in sources.items():
            write(stage, name, content)
        write(stage, "Data.lean", data)
        schedule(stage, cert, blocks, defs, helpers)
        write(stage, "Main.lean", main)
        write(stage, "certificates/c11.json", cert_bytes)
        write(stage, "certificates/incumbent.json", baseline_bytes)
        files = sorted(p for p in stage.rglob("*") if p.is_file())
        manifest = "".join(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(stage).as_posix()}\n"
                           for p in files)
        write(stage, "sources.sha256", manifest)
        # Exclusive reservation rejects concurrent writers or pre-existing directories.
        dest.mkdir()
        stage.replace(dest)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", required=True, type=Path, help="candidate in sibling certificates/c11.json format")
    parser.add_argument("--baseline", required=True, type=Path, help="independent JSON containing exact M and d (or dimension)")
    parser.add_argument("--baseline-sha256", help="also pin the exact baseline file bytes")
    parser.add_argument("--out", required=True, type=Path, help="new isolated project directory")
    parser.add_argument("--predecessor", type=Path, default=DEFAULT_SOURCE, help="v1.0.0 source directory")
    parser.add_argument("--rational", metavar="P/Q", help="exact rational (default: candidate L.num/L.den or Lnum/Lden)")
    parser.add_argument("--supplied-baseline", action="store_true",
                        help="later comparisons: emit comparison_bound against supplied M/dimension instead of Stage 1")
    args = parser.parse_args()
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    try:
        generate(args)
    except (OSError, KeyError, TypeError, ValueError) as error:
        parser.exit(1, f"generation failed: {error}\n")
    print(f"Generated Lean sources in {args.out}; kernel replay pending.")


if __name__ == "__main__":
    main()
