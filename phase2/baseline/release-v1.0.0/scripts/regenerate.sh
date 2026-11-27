#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
export LC_ALL=C
export PYTHONHASHSEED=0
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
original=baseline/protti
r10=$original/shannon_checked_release/received/C11_Diagnostic_Sprint_R10_2026-09-09
r6=$original/r6_checked_release/frozen/compiled/C11_TYPED_d213.json

python3 -B - <<'PY'
import csv
import hashlib
from pathlib import Path

with Path("baseline/SOURCES.tsv").open(encoding="utf-8", newline="") as manifest:
    for entry in csv.DictReader(manifest, delimiter="\t"):
        source = Path("baseline") / entry["local_file"]
        if hashlib.sha256(source.read_bytes()).hexdigest() != entry["sha256"]:
            raise SystemExit(f"Source checksum mismatch: {source}")
PY

python3 -B lifting/augment.py "$r10/inputs/FROZEN_INPUTS.json" "$r6" \
  "$r10/certificates/NEW_TERMINAL.json" typed > "$scratch/changes.rows"
cmp measurements/augment-typed.rows "$scratch/changes.rows"
python3 -B lifting/export_certificate.py "$original" "$scratch/changes.rows" "$scratch/c11.json"
cmp certificates/c11.json "$scratch/c11.json"
python3 -B lifting/emit_tables.py "$scratch/c11.json" "$scratch"
diff -r CodeTables "$scratch/CodeTables"
cmp Schedule.lean "$scratch/Schedule.lean"
python3 -B lifting/ablation.py "$scratch/c11.json" "$r6" \
  "$r10/certificates/NEW_TERMINAL.json" > "$scratch/ablation.tsv"
cmp measurements/ablation.tsv "$scratch/ablation.tsv"
echo 'Reproduced the additions, certificate, Lean tables and schedule, and ablation TSV byte-for-byte.'
