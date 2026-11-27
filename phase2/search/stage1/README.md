# Stage 1: exact weighted MWIS coordinate ascent for C11

This directory is self-contained. It reads the frozen 31-table C11
certificate, searches the 30 non-root internal tables, keeps the root table
unchanged, and writes a verifier-compatible candidate certificate plus compact
edit and evidence records.

The implementation uses only the C++ standard library and OpenMP. It includes
its own exact unsigned integer and JSON parser, so it does not require Boost
`cpp_int` or nlohmann/json headers.

## Search model

A table cell is `(output label, child word)`. Two cells conflict exactly when

```text
(same output label OR separated output labels)
AND
no child coordinate is separated.
```

For the current DAG state, the program computes every node-row count bottom-up.
It then computes exact adjoints by differentiating the root count backward
through all internal table formulas. The local score of a candidate cell is its
child-product rectangle count multiplied by the exact root influence of its
output row. These scores are generally nonuniform across cells.

For each internal table, candidates with zero, one, or two current blockers are
partitioned into blocker jobs. Jobs include:

- insertion-only moves;
- one-for-k moves, including one-for-two;
- two-for-k moves;
- cells obtained by safe false-twin canonical retyping;
- sep-preserving automorphism twists.

Every processed job runs exact branch-and-bound for each insertion cardinality
`1..MAX_K` in the decomposed candidate list. Exact root counts are then
recomputed over all 31 original table formulas for the highest-ranked
proposals. Only the best strictly improving proposal in a round is accepted.
The next round rebuilds all row weights, adjoints, candidates, and jobs.

## Quick first remote run

From this directory:

```sh
JOBS=12 MAX_ROUNDS=1 ./run_stage1.sh
```

The driver defaults to `CERT=data/c11.json`, compiles into `build/`, and writes
to `stage1_run/`.

Safer short sweep:

```sh
JOBS=12 \
MAX_ROUNDS=1 \
MAX_K=3 \
JOB_NODE_BUDGET=400 \
MAX_JOBS_PER_NODE=96 \
MAX_ROOT_EVALS_PER_NODE=64 \
./run_stage1.sh
```

Deeper bounded sweep:

```sh
JOBS=12 \
MAX_ROUNDS=4 \
MAX_K=5 \
JOB_NODE_BUDGET=4000 \
MAX_JOBS_PER_NODE=768 \
MAX_ROOT_EVALS_PER_NODE=256 \
MAX_CANDIDATES_PER_LABEL=160 \
./run_stage1.sh
```

The first run intentionally covers all 30 internal nodes quickly. Repeat or
raise budgets after checking `stage1-evidence.json`.

## Outputs

- `stage1_run/c11-candidate.json`: full candidate certificate. The original
  `Lnum/Lden`, schedule, bases, separation relation, root table, and target
  constants remain present.
- `stage1_run/candidate-edits.json`: compact deterministic accepted edits.
- `stage1_run/stage1-evidence.json`: node coverage, candidate counts, blocker
  jobs, budget hits, local branch counts, and exact root reevaluations.

Set `VERIFY_PY` to run an independent Python verifier after the C++ search:

```sh
VERIFY_PY=../../../verify.py JOBS=12 ./run_stage1.sh
```

The path above is relative to this directory in the normal staged tree.

## Budgets and limits

- A candidate cap is applied independently to each output label.
- Only cells with at most two blockers enter local jobs.
- Blocker jobs are ranked by an exact adjoint upper score and may be truncated.
- Each exact-size local MWIS DFS has a fixed node budget.
- Exact root arm evaluation is limited per node and round.
- Candidate beam and retyping neighborhoods are finite.

All limits are recorded. `local_budget_hits=0` means every retained local
`1..MAX_K` solve completed its branch-and-bound within the configured budget.
Nonzero values identify where the decomposition or budget was binding.

The exit status is zero after a complete program execution even when no strict
root gain is found. Use the `strict_gain` field and exact final root to classify
the search outcome.

## Packaging

```sh
./package_stage1.sh
```

This creates `shannon-stage1-code-data.tar.gz` and its SHA-256 file inside this
directory. The archive contains the source, driver, documentation, and copied
`data/c11.json`; it excludes build products and run outputs.
