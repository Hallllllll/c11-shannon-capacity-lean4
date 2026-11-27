# Generate the C11 Lean project

Run from the Phase 2 package root with Python 3.11 or later. The candidate argument is the complete, finalized substitution certificate. The output path must be new.

```sh
python3 formal/generate.py \
  --certificate /path/to/finalized.json \
  --baseline verification/baseline-v1.0.0.json \
  --out formal/candidate-project
```

The generator reads the bundled `baseline/release-v1.0.0` by default. For a different layout, pass `--predecessor /path/to/c11-shannon-capacity-lean4`. The emitter verifies the predecessor files against `predecessor.sha256`. Copy the entire `formal/` generator directory when relocating the script.

## Inputs and theorem

- The candidate may use the finalizer's `d`, `M`, and `L: {"num":"…","den":"…"}`, or the predecessor's `dimension`, `M`, `Lnum`, and `Lden`. An integer `L` declares the alphabet size. Use `--rational P/Q` to supply the rational separately. If several representations appear, their exact values must agree.
- Supply an independent baseline JSON with `M` and either `d` or `dimension`. A full reference certificate also works. Candidate-embedded incumbent fields are ignored. Stage 1 enforces the tagged v1.0.0 cardinality and degree 213. The optional `--baseline-sha256 HEX` additionally binds the input bytes.
- For a later incumbent, add `--supplied-baseline` and pass its independent baseline file. The resulting public theorem is `OddCycle.Certificate.comparison_bound`. Under the Stage 1 pin its name is `OddCycle.Certificate.record_bound`. Both types contain the literal baseline count and degree, rational numerator and denominator, and candidate count and degree.
- Write the incumbent as `B^(1/e)` and the candidate as `M^(1/d)`. For an interior rational, the type states `B^(1/e) < p/q`, `p/q < M^(1/d)`, and `M^(1/d) ≤ theta 11`. If the finalizer supplies the exact candidate root, the second relation is equality. Lean decides the exact natural-number comparisons using the respective degrees. `exists_code` states the existence of an independent set of exactly the literal candidate size.
- The generator infers the alphabet size from the nonempty square Boolean `sep` matrix. Each named base supplies one row per label of vertex IDs in the third power of C11, encoded as `x + 11*y + 121*z`. Internal tables supply one row per label and terminal tables one row total. Each node has positive arity and refers to earlier children. A fresh label can have an empty base row and acquire arbitrary valid words at an internal node.
- Python checks dimensions, counts, ranges, table shape, and the exact rational comparison. It rebuilds all literal data and invokes the predecessor's trie and child-vector printers. Lean's `inside`, `between`, `sparseOK`, `rowOK`, and `rowWeight` obligations carry the geometric and counting proofs. Generation alone gives no Lean verification result.

## Independent replay

The output includes the pinned Lake project, all Lean modules, exact copies of both inputs at `certificates/c11.json` and `certificates/incumbent.json`, and a deterministic `sources.sha256` manifest. It can be moved off the generator machine. From the generated directory on the designated build machine, verify the manifest, provision the pinned dependencies, build, and replay every project module. For example, in Bash with the pinned dependencies available:

```bash
set -euo pipefail
sha256sum --check sources.sha256
lake build
while read -r hash source; do
  [[ $source == *.lean ]] || continue
  module=${source%.lean}
  lake env leanchecker --verbose "${module//\//.}"
done < sources.sha256
lake env lean Main.lean
```

The audit planner uses its defaults for `Data.lean` (`rowData`, `rows`, `hi`) and `Schedule.lean` (`M`, `countFinal`). Base sections follow sorted certificate names. The audit planner selects `v` when present, otherwise the first base. Use `--base-name NAME` to select another base. From the workspace:

```sh
python3 research_workspace_shannon_phase2/audit/negative_replay.py \
  formal/candidate-project \
  --certificate certificates/c11.json --plan
```

This last command locates mutations. The remote audit runner performs the negative builds and restored control.

For the lightweight generator regression suite in this workspace, run `python3 -B research_workspace_shannon_phase2/formal/test_generate.py` with Python 3.11 or newer. It exercises the finalizer and audit planner, historical release input, a 71-label mixed-arity DAG, exact-root equality, and deterministic regeneration. Test projects are temporary.
