#!/usr/bin/env python3
"""Emit and independently regenerate a physical C13 certificate for Lean 4."""

import argparse
from collections import Counter
from hashlib import sha256
import json
from math import prod
from pathlib import Path
import re
import runpy
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PHASE = HERE.parent.parent
GEN = runpy.run_path(str(HERE.parent / "generate.py"))
require, write, numbers = (GEN[k] for k in ("require", "write", "numbers"))
HEADER, END = GEN["HEADER"], GEN["END"]
BASELINE = PHASE / "baseline/stage3/c13.json"
MEASURED = PHASE / "measurements/stage3/c13/c13-tables.json"
BASE_HASH = "210af2b9df5cd2e5f2cf54d05dfa7b37770e6da60e8eab9e62ee289a484ea316"
MEASURED_HASH = "cc20017fed18300254d41f592995e9d0d8e8070adee35518bc9beef2b84efc4a"
FAMILIES = ("R1", "Rf")


def pinned(path, digest):
    obj, raw = GEN["read_object"](path)
    require(sha256(raw).hexdigest() == digest, f"SHA256 mismatch: {path}")
    return obj, raw


def pair(obj):
    p = GEN["positive"]
    require(p(obj["n"], "n") == 13, "expected C13")
    d = p(obj.get("d", obj.get("dimension")), "dimension")
    if "dimension" in obj:
        require(p(obj["dimension"], "dimension") == d, "dimension aliases disagree")
    return p(obj["M"], "M"), d


def ratio(c, baseline, option):
    m, d = pair(c)
    b, e = pair(baseline)
    require(m**e > b**d, "candidate root must strictly exceed the pinned incumbent")
    if option or isinstance(c.get("L"), dict) or "Lnum" in c or "Lden" in c:
        p, q = GEN["target_ratio"](c, option)
    else:
        # Keep the exact floor of q times the incumbent root, digit by digit.
        floor, q = 0, 1
        while (floor + 1) ** e <= b:
            floor += 1
        while (floor + 1) ** d >= m * q**d:
            q *= 10
            floor *= 10
            while (floor + 1) ** e <= b * q**e:
                floor += 1
        p = floor + 1
    require(b * q**e < p**e and p**d < m * q**d, "strict rational interpolation failed")
    return dict(
        I=b, E=e, M=m, D=d, P=p, Q=q, REL="<", LEMMA="ratio_lt_root", THEOREM="comparison_bound"
    )


def physical_key(v):
    a, b, c, d, e, f = ((v // k) % 13 for k in (371293, 28561, 2197, 169, 13, 1))
    s = ((((b - 2 * a) % 13) * 13 + (d + 2 * c) % 13) * 13 + e) * 13 + (f - a) % 13
    return s, 13 * a + c


def physical(c, witness):
    require(set(c["bases"]) == set(FAMILIES) == set(witness["base_syndromes"]), "expected R1 and Rf")
    alpha = len(c["sep"])
    all_fibres, rows = {}, {}
    for name in FAMILIES:
        data = c["bases"][name]
        measured = witness["base_syndromes"][name]
        require(isinstance(data, list) and len(data) == alpha, f"{name} alphabet mismatch")
        require(len(measured) <= alpha, f"{name} has fewer labels than its pinned witness")
        rows[name] = []
        for i, vertices in enumerate(data):
            require(isinstance(vertices, list), f"invalid physical row {name}[{i}]")
            grouped = {}
            for v in vertices:
                require(type(v) is int and 0 <= v < 13**6, f"invalid physical ID {name}[{i}]")
                s, k = physical_key(v)
                slots = grouped.setdefault(s, {})
                require(k not in slots, f"duplicate physical vertex {name}[{i}]")
                slots[k] = v
            syndromes = sorted(grouped)
            require(
                syndromes == (measured[i] if i < len(measured) else []),
                f"physical row disagrees with pinned syndrome witness: {name}[{i}]",
            )
            for s, slots in grouped.items():
                require(len(slots) == 169, f"incomplete physical fibre {name}[{i}] syndrome {s}")
                ids = [slots[k] for k in range(169)]
                require(all_fibres.setdefault(s, ids) == ids, f"inconsistent fibre {s}")
            rows[name].append(syndromes)
    return rows, all_fibres


def make_data(stage, c, rows):
    sep = c["sep"]
    n = len(sep)
    require(
        n and all(isinstance(r, list) and len(r) == n and all(type(x) is bool for x in r) for r in sep),
        "expected a square Boolean sep matrix",
    )
    require(
        all(not sep[i][i] and all(sep[i][j] == sep[j][i] for j in range(i)) for i in range(n)),
        "sep must be symmetric and irreflexive",
    )
    if "L" in c and not isinstance(c["L"], dict):
        require(GEN["positive"](c["L"], "L") == n, "declared alphabet size differs")
    masks = [sum(int(x) << j for j, x in enumerate(r)) for r in sep]
    write(
        stage,
        "Labels.lean",
        "import CheckedTable\n\n"
        + HEADER
        + f"abbrev A := Fin {n}\nprivate def sepMasks : Array Nat := #[{numbers(masks)}]\n"
        + "def sep (a b : A) : Bool := (sepMasks[a.val]?.getD 0).testBit b.val\n"
        + END,
    )
    parts, blocks = [], {}
    for j, name in enumerate(FAMILIES):
        sizes = list(map(len, c["bases"][name]))
        literal = ",\n  ".join("[" + numbers(r) + "]" for r in rows[name])
        ns = f"Base{j}"
        parts.append(f"""namespace {ns}

def rowData : Array (List Nat) := #[
  {literal}
]
def rows (a : A) : List Nat := rowData[a.val]?.getD []
private def weightData : Array Nat := #[{numbers(sizes)}]
def weights (a : A) : Nat := weightData[a.val]?.getD 0

theorem hv : ∀ a, C13Base.validRow (rows a) = true := by decide
theorem hi : ∀ a, C13Base.inside (rows a) = true := by decide
theorem hc : ∀ a b, sep a b = true → C13Base.between (rows a) (rows b) = true := by decide
theorem weightEq : ∀ a, 169 * (rows a).length = weights a := by decide
def baseBlock : Block 13 sep 6 weights :=
  let b := C13Base.block sep rows hv hi hc
  ⟨b.family, fun a => (b.sizes a).trans (weightEq a)⟩

end {ns}
""")
        blocks[name] = GEN["Block"](6, sizes, ns + ".weights", ns + ".baseBlock")
    write(stage, "Data.lean", "import Labels\nimport C13Base\n\n" + HEADER + "\n".join(parts) + END)
    return blocks


def make_bridge(stage, rows, fibres):
    # Each concrete ID comes from the physical JSON. Sharing identical fibres
    # across both bases avoids repeating their kernel equality checks.
    write(stage, "PhysicalWitness.lean", (HERE / "PhysicalWitness.lean").read_bytes())
    ordered = sorted(fibres)
    imports = ["import Data"]
    for start in range(0, len(ordered), 32):
        mod = f"Physical.Part{start // 32 + 1}"
        imports.append("import " + mod)
        defs = [
            f"def fibre{s} : PhysicalFibre := ⟨{s}, [{numbers(fibres[s])}], by decide⟩\n"
            for s in ordered[start : start + 32]
        ]
        write(
            stage,
            mod.replace(".", "/") + ".lean",
            "import PhysicalWitness\n\n"
            + "namespace OddCycle.Certificate\nset_option maxRecDepth 30000\nset_option maxHeartbeats 0\n\n"
            + "\n".join(defs)
            + END,
        )
    defs = []
    for j, name in enumerate(FAMILIES):
        literal = ",\n  ".join("[" + ", ".join(f"fibre{s}" for s in r) + "]" for r in rows[name])
        defs.append(f"""namespace Base{j}
private def byLabel : Array (List PhysicalFibre) := #[
  {literal}
]
def physicalFibres (a : A) := byLabel[a.val]?.getD []
private theorem rowAgreement : ∀ a, (physicalFibres a).map PhysicalFibre.syndrome = rows a := by decide
theorem physical_membership (a : A) (u : ShannonBounds.BaseC13.Code) :
    u ∈ ShannonBounds.BaseC13.Pre (rows a) ↔ u.val ∈ (physicalFibres a).flatMap PhysicalFibre.ids :=
  mem_pre_ids _ _ (rowAgreement a) u

theorem block_membership (a : A) (u : ShannonBounds.BaseC13.Code) :
    ShannonBounds.CapC13.codeEquiv u ∈ baseBlock.family.P a ↔
      u.val ∈ (physicalFibres a).flatMap PhysicalFibre.ids := by
  have hb : ∀ s ∈ rows a, s < 28561 := by
    intro s hs
    exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (hv a)).1 s hs)
  exact (C13Base.mem_block sep rows hv hi hc a u).trans
    ((ShannonBounds.BaseC13.mem_Pre hb u).symm.trans (physical_membership a u))
end Base{j}
""")
    write(
        stage,
        "PhysicalBindings.lean",
        "\n".join(imports + ["import PhysicalWitness"]) + "\n\n" + HEADER + "\n".join(defs) + END,
    )


def trie_count(words, weights):
    # Independent of the flat sum/product recurrence emitted by the schedule.
    if not words:
        return 0
    if not weights:
        require(words == [[]], "duplicate or malformed trie leaf")
        return 1
    tails = {}
    for head, *tail in words:
        tails.setdefault(head, []).append(tail)
    return sum(weights[0][a] * trie_count(group, weights[1:]) for a, group in tails.items())


def make_schedule(stage, c, blocks, helpers, base_rows):
    tables, root = c["tables"], c["root"]
    arities = GEN["validate_tables"](tables, len(c["sep"]))
    independent = {k: ([169 * len(r) for r in v], {k: 1}) for k, v in base_rows.items()}
    vector = helpers["vector"]
    defs, imports, emitted = [], ["import Composition", "import PhysicalBindings"], {}
    for i, node in enumerate(c["nodes"]):
        name, cs, key = (node[k] for k in ("name", "children", "table"))
        require(isinstance(name, str) and name and name not in blocks, "duplicate or invalid node")
        require(
            isinstance(cs, list) and cs and all(k in blocks and k != root for k in cs),
            f"{name}: children must precede parent",
        )
        require(key in tables and arities[key] in (None, len(cs)), f"{name}: inconsistent table arity")
        rows, terminal, kids, q = tables[key], name == root, [blocks[k] for k in cs], len(cs)
        require(len(rows) == (1 if terminal else len(c["sep"])), f"{name}: wrong number of rows")
        sys.setrecursionlimit(max(sys.getrecursionlimit(), 4 * q + 100))
        table_key = (key, q, terminal)
        if table_key not in emitted:
            tid, mod = f"t{i}", f"CodeTables.Part{i + 1}"
            emitted[table_key] = tid
            decl = GEN["table_module"](tid, rows, q, terminal, helpers["trie"])
            write(stage, mod.replace(".", "/") + ".lean", "import Labels\n\n" + HEADER + decl + END)
            imports.append("import " + mod)
        tid = emitted[table_key]
        dim = sum(b.dim for b in kids)
        sizes = [sum(prod(b.sizes[a] for b, a in zip(kids, w)) for w in r) for r in rows]
        multiplicities = Counter()
        for k in cs:
            multiplicities.update(independent[k][1])
        independent[name] = (
            [trie_count(r, [independent[k][0] for k in cs]) for r in rows],
            multiplicities,
        )
        require(
            independent[name][0] == sizes and 6 * sum(multiplicities.values()) == dim,
            f"independent size/dimension mismatch at {name}",
        )
        defs += [
            f"private def e{i} : Fin {q} → ℕ := {vector([str(k.dim) for k in kids])}",
            f"private def W{i} : Fin {q} → A → ℕ := {vector([k.weights for k in kids])}",
            f"private def ch{i} : (j : Fin {q}) → Block 13 sep (e{i} j) (W{i} j) :=\n  {vector([k.block for k in kids])}",
        ]
        if terminal:
            require((sizes[0], dim) == pair(c), "recomputed root differs from declared count/dimension")
            defs += [
                f"def M : ℕ := {sizes[0]}",
                f"private theorem countFinal : rowWeight {tid} W{i} = M := by decide",
                f"theorem independence : M ≤ alpha 13 {dim} :=\n  Block.finish e{i} W{i} ch{i} {tid} ok_{tid} M countFinal",
            ]
        else:
            defs += [
                f"private def wt{i} : Array ℕ := #[{numbers(sizes)}]",
                f"private def w{i} (a : A) : ℕ := wt{i}[a.val]?.getD 0",
                f"private theorem count{i} : ∀ a, rowWeight (lookupRow {tid} a) W{i} = w{i} a := by decide",
                f"private def b{i} : Block 13 sep {dim} w{i} :=\n  Block.join e{i} W{i} ch{i} {tid} ok_{tid} w{i} count{i}",
            ]
        blocks[name] = GEN["Block"](dim, sizes, f"w{i}", f"b{i}")
    require(root in blocks and root not in FAMILIES, "missing root node")
    require({key for key, _, _ in emitted} == set(tables), "unused table in certificate")
    write(stage, "Schedule.lean", "\n".join(imports) + "\n\n" + HEADER + "\n".join(defs) + END)
    return dict(independent[root][1])


def project_graph(stage, lake):
    modules = {
        p.relative_to(stage).with_suffix("").as_posix().replace("/", "."): p
        for p in stage.rglob("*.lean")
    }
    graph = {}
    for name, p in modules.items():
        imports = re.findall(r"^import\s+([^\n]+)", p.read_text(), re.M)
        deps = [d for line in imports for d in line.split() if not d.startswith("Mathlib.")]
        require(
            all(d in modules for d in deps),
            f"missing local import in {name}: {set(deps) - modules.keys()}",
        )
        graph[name] = deps
    order, visiting, seen = [], set(), set()

    def visit(name):
        require(name not in visiting, f"import cycle at {name}")
        if name in seen:
            return
        visiting.add(name)
        for d in graph[name]:
            visit(d)
        visiting.remove(name)
        seen.add(name)
        order.append(name)

    visit("Main")
    require(seen == set(modules), f"unreachable Lean modules: {set(modules) - seen}")
    config = lake.split("[[lean_lib]]")[0].replace('["Main", "ShannonBounds"]', '["Main"]')
    for root in sorted({n.split(".")[0] for n in modules}):
        config += f'[[lean_lib]]\nname = "{root}"\n'
        if root not in modules:
            config += f'globs = ["{root}.+"]\n'
        config += "\n"
    write(stage, "lakefile.toml", config)
    write(stage, "modules.txt", "\n".join(order) + "\n")
    return len(modules)


def generate(stage, args):
    c, raw = GEN["read_object"](args.certificate)
    b, braw = pinned(args.baseline, BASE_HASH)
    witness, wraw = pinned(args.base_witness, args.witness_sha256)
    require(c["base_dimension"] == 6 and type(c["base_dimension"]) is int, "expected base dimension 6")
    values = ratio(c, b, args.rational)
    rows, fibres = physical(c, witness)
    sources = GEN["pinned_sources"](args.predecessor)
    helpers = {"__name__": "c13_table_helpers"}
    exec(compile(sources["lifting/emit_tables.py"], "lifting/emit_tables.py", "exec"), helpers)
    for name in (
        "Spec.lean",
        "CheckedTable.lean",
        "Composition.lean",
        "lean-toolchain",
        "lake-manifest.json",
        "LICENSE",
        *(k for k in sources if k.startswith("ShannonBounds/")),
    ):
        write(stage, name, sources[name])
    write(stage, "NOTICE", (HERE / "NOTICE-prefix.txt").read_bytes() + sources["NOTICE"])
    for line in (HERE / "base_modules.sha256").read_text().splitlines():
        expected, filename = line.split()
        module = args.base_modules / filename
        if filename == "C13Base.lean" and args.base_revision == "initial":
            expected = "b122a1f0c8eaf6f3d81fb2aa617d47516a757e08686dfdc726e8b2aae07ffb00"
            module = args.base_modules / "initial" / filename
        source = module.read_bytes()
        require(sha256(source).hexdigest() == expected, f"unexpected proof module: {filename}")
        write(stage, filename, source)
    blocks = make_data(stage, c, rows)
    make_bridge(stage, rows, fibres)
    multiplicities = make_schedule(stage, c, blocks, helpers, rows)
    template = (
        (HERE.parent / "Main.lean.in")
        .read_text()
        .replace("import Schedule\n", "import Schedule\n\nset_option maxRecDepth 30000\nset_option exponentiation.threshold 1024\n")
        .replace("Power 11 ", "Power 13 ")
        .replace("theta 11", "theta 13")
    )
    main = re.sub(r"@([A-Z]+)@", lambda m: str(values[m[1]]), template)
    main += "\n#print axioms OddCycle.Certificate.integer_comparison\n#print axioms OddCycle.Certificate.root_bound\n"
    for j in range(2):
        main += f"#print axioms OddCycle.Certificate.Base{j}.baseBlock\n#print axioms OddCycle.Certificate.Base{j}.block_membership\n"
    write(stage, "Main.lean", main)
    count = project_graph(stage, sources["lakefile.toml"].decode())
    write(stage, "certificates/c13.json", raw)
    write(stage, "certificates/incumbent.json", braw)
    write(stage, "certificates/measured.json", wraw)
    report = dict(
        labels=len(c["sep"]),
        nodes=len(c["nodes"]),
        dimension=values["D"],
        M=str(values["M"]),
        numerator=str(values["P"]),
        denominator=str(values["Q"]),
        leaves=multiplicities,
        modules=count,
        unique_physical_fibres=len(fibres),
        physical_row_entries={k: sum(map(len, rs)) for k, rs in c["bases"].items()},
        words=sum(len(r) for t in c["tables"].values() for r in t),
    )
    write(stage, "generation.json", json.dumps(report, indent=2) + "\n")
    files = sorted(p for p in stage.rglob("*") if p.is_file())
    write(
        stage,
        "sources.sha256",
        "".join(
            f"{sha256(p.read_bytes()).hexdigest()}  {p.relative_to(stage).as_posix()}\n" for p in files
        ),
    )
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True, help="new isolated project directory")
    parser.add_argument(
        "--baseline", type=Path, default=BASELINE, help="must match the exact Stage 3 C13 pin"
    )
    parser.add_argument("--base-witness", type=Path, default=MEASURED)
    parser.add_argument(
        "--witness-sha256", default=MEASURED_HASH, help="pin for the measured base_syndromes reference"
    )
    parser.add_argument("--base-modules", type=Path, default=HERE / "base_modules")
    parser.add_argument(
        "--base-revision",
        choices=("optimized", "initial"),
        default="optimized",
        help="select the pinned C13Base revision used on the build host",
    )
    parser.add_argument("--predecessor", type=Path, default=GEN["DEFAULT_SOURCE"])
    parser.add_argument("--rational", metavar="P/Q", help="must agree with any certificate rational")
    args = parser.parse_args()
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    try:
        require(not args.out.exists() and not args.out.is_symlink(), "output path must be new")
        args.out.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix=".c13-generate-", dir=args.out.parent) as tmp:
            first, second = Path(tmp) / "first", Path(tmp) / "second"
            report = generate(first, args)
            generate(second, args)
            files = sorted(p.relative_to(first) for p in first.rglob("*") if p.is_file())
            require(
                files == sorted(p.relative_to(second) for p in second.rglob("*") if p.is_file()),
                "regeneration changed the file inventory",
            )
            for p in files:
                require(
                    (first / p).read_bytes() == (second / p).read_bytes(), f"regeneration changed {p}"
                )
            args.out.mkdir()
            first.replace(args.out)
        print(
            f"{args.out}: {report['modules']} Lean modules byte-identical across two generations; "
            f"{report['nodes']} nodes, {report['labels']} labels, dimension {report['dimension']}."
        )
    except (OSError, KeyError, ValueError, TypeError) as e:
        parser.exit(1, f"generation failed: {e}\n")


if __name__ == "__main__":
    main()
