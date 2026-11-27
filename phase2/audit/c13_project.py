#!/usr/bin/env python3
"""Audit the emitted C13 project and plan or replay its negative controls."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re

from audit_emitted import audit, parse_literal
from c13_fibres import FIBRE_SIZE, check_geometry, fibre, lean_forbidden, mutation, project_rows
from negative_replay import Patch, check_definitions, digest, only, plan_claim, replay, require


FAMILIES = ("R1", "Rf")
DEFINITIONS = Path(__file__).with_name("c13-definitions.sha256")
PINNED_FILES = {
    "C13Base.lean", "C13Fibres.lean", "C13Geometry.lean", "C13Graph.lean", "PhysicalWitness.lean",
    "CheckedTable.lean", "Composition.lean", "Spec.lean", "ShannonBounds/Defs.lean",
    "ShannonBounds/Lift.lean", "ShannonBounds/Layered.lean", "lean-toolchain",
}


def sections(data):
    found = list(re.finditer(r"^namespace Base([01])\s*\n([\s\S]*?)^end Base\1$", data, re.MULTILINE))
    require([m[1] for m in found] == ["0", "1"], "unexpected emitted C13 base namespace layout")
    return dict(zip(FAMILIES, found, strict=True))


def arrays(section):
    return only(r"^def rowData : Array \(List Nat\) := #(\[[\[\]\d,\s]+\])", section)


def compare_bridge(project, projected):
    bindings = (project / "PhysicalBindings.lean").read_text()
    imported = re.findall(r"^import (Physical\.Part\d+)$", bindings, re.MULTILINE)
    require(len(imported) == len(set(imported)), "duplicate physical part import")
    paths = {project / (name.replace(".", "/") + ".lean") for name in imported}
    require(paths == set((project / "Physical").glob("*.lean")), "physical module coverage differs")
    defined = {}
    for path in sorted(paths):
        for suffix, s, literal in re.findall(
            r"^def fibre(\d+) : PhysicalFibre := ⟨(\d+), (\[[\d, ]*\]), by decide⟩$",
            path.read_text(), re.MULTILINE):
            s = int(s)
            require(s == int(suffix) and s not in defined, f"duplicate/misnamed physical fibre {s}")
            ids = parse_literal(literal)
            require(len(ids) == FIBRE_SIZE and set(ids) == fibre(s), f"physical IDs differ for fibre {s}")
            # enc enumerates k=13*w0+w2. The encoded IDs must also match this order.
            require(ids == sorted(ids, key=lambda x: 13*(x // 371293) + x // 2197 % 13),
                    f"physical fibre order differs for {s}")
            defined[s] = ids
    used = set()
    for name, section in sections(bindings).items():
        array = only(r"^private def byLabel : Array \(List PhysicalFibre\) := #(\[[\s\S]*?\])\n"
                     r"def physicalFibres ", section[2])
        actual = parse_literal(re.sub(r"\bfibre(\d+)\b", r"\1", array[1]))
        require(actual == projected[name], f"Lean physical binding differs for {name}")
        only(r"^private theorem rowAgreement : ∀ a, \(physicalFibres a\)\.map "
             r"PhysicalFibre\.syndrome = rows a := by decide$", section[2])
        only(r"^theorem block_membership \(a : A\) \(u : ShannonBounds\.BaseC13\.Code\) :\n"
             r"    ShannonBounds\.CapC13\.codeEquiv u ∈ baseBlock\.family\.P a ↔\n"
             r"      u\.val ∈ \(physicalFibres a\)\.flatMap PhysicalFibre\.ids := by$", section[2])
        used.update(s for row in actual for s in row)
    require(defined.keys() == used, "missing or unused physical fibre declarations")
    return len(defined)


def base_data(project, cert, data):
    require((int(cert["n"]), int(cert["base_dimension"]), len(cert["sep"])) == (13, 6, 85),
            "expected 85-label C13^6 data")
    emitted = {name: parse_literal(arrays(section[2])[1]) for name, section in sections(data).items()}
    project_rows(cert["bases"], emitted)
    forbidden = lean_forbidden((project / "C13Base.lean").read_text())
    check_geometry(emitted, cert["sep"], forbidden)
    return emitted, forbidden


def read_bases(project, cert, data):
    registered = (project / "modules.txt").read_text().splitlines()
    modules = set()
    for directory, children, files in os.walk(project):
        children[:] = [name for name in children if name not in (".lake", ".git")]
        modules.update(".".join((Path(directory) / name).relative_to(project).with_suffix("").parts)
                       for name in files if name.endswith(".lean"))
    require(len(registered) == len(set(registered)) and set(registered) == modules,
            "generated module inventory differs from sources")
    emitted, _ = base_data(project, cert, data)
    states = {}
    for ordinal, (name, section) in enumerate(sections(data).items()):
        counts = [FIBRE_SIZE * len(row) for row in emitted[name]]
        weights = only(r"^private def weightData : Array Nat := #(\[[\d\s,]+\])", section[2])
        require(parse_literal(weights[1]) == counts, f"{name}: emitted physical weights differ")
        only(r"^def baseBlock : Block 13 sep 6 weights :=\n"
             r"  let b := C13Base.block sep rows hv hi hc\n"
             r"  ⟨b.family, fun a => \(b.sizes a\).trans \(weightEq a\)⟩$", section[2])
        states[name] = 6, counts, f"Base{ordinal}.baseBlock", f"Base{ordinal}.weights"
    compare_bridge(project, emitted)
    return states


def plan(project, args, cert):
    data_bytes = (project / "Data.lean").read_bytes()
    data = data_bytes.decode()
    emitted, forbidden = base_data(project, cert, data)
    witness = mutation(emitted, cert["sep"], forbidden)
    section = sections(data)[witness["base"]]
    array = arrays(section[2])
    row = list(re.finditer(r"\[[\d,\s]*\]", array[1]))[witness["family"]]
    number = list(re.finditer(r"\d+", row[0]))[witness["index"]]
    start = section.start(2) + array.start(1) + row.start() + number.start()
    end = start + len(number[0])
    require(int(data[start:end]) == witness["old"], "wrong C13 mutation location")
    updated = data[:start] + str(witness["new"]) + data[end:]
    proof = only(r"^theorem hi : ∀ a, C13Base.inside \(rows a\) = true := by decide$", section[2])
    line = data.count("\n", 0, section.start(2) + proof.start()) + 1
    adjacency = Patch("Data.lean", updated, sha256(data_bytes).hexdigest(), line,
                      "C13Base.inside (rows a) = true", witness)
    return {"01-adjacent": adjacency, "02-m-plus-one": plan_claim(project, args, int(cert["M"]))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path)
    parser.add_argument("--certificate", default="certificates/c13.json",
                        help="physical certificate relative to the actual project")
    parser.add_argument("--certificate-sha256", required=True)
    parser.add_argument("--baseline-sha256", required=True)
    parser.add_argument("--definitions", type=Path, default=DEFINITIONS)
    parser.add_argument("--plan", action="store_true")
    parser.add_argument("--evidence", type=Path, help="new remote evidence directory for the timed replay")
    parser.add_argument("--cores")
    parser.add_argument("--mathlib-rev", default="fc4f59e577feb1a4956671bc04ac18aaaf8cd842")
    args = parser.parse_args()
    project = args.project.resolve(strict=True)
    require(not (args.plan and args.evidence), "select at most one replay mode")
    relative = args.certificate
    args.certificate = (project / relative).resolve(strict=True)
    require(args.certificate.is_relative_to(project), "certificate must be part of the emitted project")
    require(digest(args.certificate) == args.certificate_sha256, "physical certificate SHA-256 mismatch")
    require(digest(project / "certificates/incumbent.json") == args.baseline_sha256, "incumbent SHA-256 mismatch")
    check_definitions(project, args.definitions, PINNED_FILES)
    if args.plan or args.evidence:
        args.claim_file = "Schedule.lean"
        args.count_theorem = "countFinal"
        cert = json.loads(args.certificate.read_bytes())
        patches = plan(project, args, cert)
        if args.evidence:
            return replay(project, args, patches,
                          restoration_check=lambda copy: audit(copy, read_bases, relative, "Labels.lean"))
        print(json.dumps({name: {"file": p.file, "line": p.proof_line,
                                 "proposition": p.proposition, "witness": p.witness}
                          for name, p in patches.items()}, indent=2))
        return 0
    print(json.dumps(audit(project, read_bases, relative, "Labels.lean"), indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
