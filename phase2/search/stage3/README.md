# Stage 3 bounded searches

This directory contains two independent bounded tracks. It does not invoke
Lean, publish anything, or claim an upper bound.

- `run_c13_search.sh` searches around the pinned Inan C13 d=522 finite seed.
- `run_c9_search.sh` runs the secondary 81-word affine C9 blocker track.

The coordinator owns the separate punctured-port 261D recursion.

## C13

The C13 input stores four-coordinate quotient syndromes. A six-coordinate
`(-1,0,1)^6` offset is projected into the 483 nonempty quotient syndromes.
The two kernel generators have size 169, and every profile count is checked in
the form `169 * quotient_count`. The local 58-label representation is an
auxiliary typed replay. The coordinator's separate 85-label conversion is the
stronger actual Inan schedule and is not modified here.

The exact Inan C13 d=522 count is pinned both in the input `N` and in a full
typed replay. Comparisons are same-dimension at d=522. The search threads the
exact base state explicitly through each node search.

The search:

- reconstructs the exact typed base weights from the pinned BPZ C13 input;
- checks all 27 non-base seed tables for pairwise separation;
- enumerates a bounded set of positive-support candidate cells;
- retains candidates with at most two current blockers;
- performs exact weighted packing for one through `K` insertions;
- recomputes the full exact root integer after every proposal;
- accepts only strict exact improvements and revalidates the changed table;
- records every searched node, all finite limits, and any budget cutoff.

Remote launch:

```sh
./run_c13_search.sh
```

Measured outputs are `stage3_run/c13/search.{time,stdout,stderr,exit}`.
Machine-readable records are `stage3_run/c13/c13-evidence.json` and
`stage3_run/c13/c13-candidate.json`.

Default scope from this directory:

```text
cycle=13
dimension=522
tables=27 as one base plus 26 substitution nodes including terminal
max_blockers=2
max_insertions=3
candidate cap=48 per output label
blocker jobs=128 per node/round
exact root evaluations=32 per node/round
DFS budget=1000 per exact insertion cardinality
```

All caps are recorded in the evidence file. A zero-gain result covers only the
configured finite search window.
