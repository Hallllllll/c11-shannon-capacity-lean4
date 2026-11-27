#!/usr/bin/env python3
"""Cross-check both Phase 2 table replays with an audited C13 fibre front end."""

import argparse
import hashlib
import json
from pathlib import Path
from runpy import run_path

from c13_fibres import FIBRE_SIZE, check_geometry, lean_forbidden, mutation, project_rows, require


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--baseline", required=True, type=Path)
    parser.add_argument("--baseline-sha256", required=True)
    parser.add_argument("--base-lean", required=True, type=Path)
    parser.add_argument("--reference-rows", type=Path,
                        help="optional syndrome-row reference, whose tables can be from an earlier search")
    parser.add_argument("--verifiers", type=Path,
                        default=Path(__file__).resolve().parent.parent / "verification")
    args = parser.parse_args()
    raw = args.certificate.read_bytes()
    verifier = run_path(str(args.verifiers / "verify.py"))
    auditor = run_path(str(args.verifiers / "audit_verify.py"))
    cert = verifier["read_json"](raw)
    require(cert == json.loads(raw, object_pairs_hook=auditor["mapping"]), "JSON readers disagree")
    require((int(cert["n"]), int(cert["base_dimension"])) == (13, 6), "expected physical C13^6")
    reference = args.baseline.read_bytes()
    require(hashlib.sha256(reference).hexdigest() == args.baseline_sha256, "reference SHA-256 mismatch")
    reference_rows = (json.loads(args.reference_rows.read_bytes())["base_syndromes"]
                      if args.reference_rows else None)
    rows = project_rows(cert["bases"], reference_rows)
    forbidden = lean_forbidden(args.base_lean.read_text())
    sep = cert["sep"]
    check_geometry(rows, sep, forbidden)
    weights = {base: tuple(FIBRE_SIZE * len(row) for row in family) for base, family in rows.items()}

    # Replace only the expensive physical base kernels. Table checks, child
    # products, cardinality checks and exact record comparisons run as shipped.
    def certified_base(n, width, physical, relation, name):
        require(n == 13 and width == 6 and physical == cert["bases"][name] and relation == sep,
                "base hook called outside the audited certificate")
        return weights[name]

    first = verifier["verify_structure"]
    first.__globals__["base_counts"] = lambda physical, n, width, relation, name: (
        certified_base(n, width, physical, relation, name))
    second = auditor["audit_structure"]
    second.__globals__["base_audit"] = lambda n, width, physical, relation, near, name: (
        certified_base(n, width, physical, relation, name))
    a = first(cert)
    b = second(cert)
    require(a == b, "Python table replays disagree")
    verifier["verify_target"](cert, a, verifier["load_baseline"](args.baseline, args.baseline_sha256))
    auditor["audit_target"](cert, b, json.loads(reference, object_pairs_hook=auditor["mapping"]))
    print(json.dumps({
        "certificate_sha256": hashlib.sha256(raw).hexdigest(),
        "baseline_sha256": args.baseline_sha256,
        "base_method": "shared exact fibre and 729-offset audit, independent verifier table replays",
        "bases": {base: {"rows": len(family), "fibres": sum(map(len, family)),
                         "physical_ids": sum(weights[base])} for base, family in rows.items()},
        "forbidden_offsets": len(forbidden),
        "nodes": len(cert["nodes"]),
        "dimension": a[1],
        "M": str(a[2]),
        "negative_candidate": mutation(rows, sep, forbidden),
    }, indent=2))


if __name__ == "__main__":
    main()
