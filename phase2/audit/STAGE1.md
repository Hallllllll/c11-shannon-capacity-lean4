# Stage 1 independent audit

The actual Stage 1 certificate passed both Phase 2 Python verifiers and an independent read of the emitted Lean sources. All three recovered dimension 213 and the same exact cardinality. The accepted rational is `5295539648669765/1000000000000000`. Exact integer powers put it strictly between the tagged incumbent and candidate roots. The candidate cardinality is approximately 0.054771% higher at the same dimension.

## Frozen definitions and differences

- The checked baseline copy matched its supplied SHA-256 manifest. The 13 core proof, datum, and verifier files sampled directly also matched release commit `3326aab9a574d33f59ddbee9aefc8f88f1f538ff`. The two frozen Python entry points returned the incumbent count. The prior independent parser was rerun on the frozen copy and read 30 emitted tables across 31 DAG nodes, including the `n24` reuse of `t23`.
- Pinned Mathlib defines a cycle edge by modular difference (+1) in either direction on `Fin n`. Strong-power adjacency additionally requires distinct full words and equality or adjacency in every coordinate. The base checker implements the complement of equality-or-adjacency by seeking a residue from 2 through 9 in a least-significant-first base-11 digit. Both Python implementations use the closed modular neighbourhood, including the (0,10) edge, then test all coordinates. [Pinned Mathlib cycle definition](https://raw.githubusercontent.com/leanprover-community/mathlib4/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/CycleGraph.lean)
- Lean's `inside` separately checks in-range IDs and list uniqueness, and its range-restricted decoder is injective. The bitset verifier explicitly rejects duplicate IDs before removing self from the conflict mask. The trie verifier rejects a repeated ID through its own-row conflict query. Across required separated families, all three reject equal vertices as conflicts. Sharing is allowed across unseparated families. Checked tries and the two Python table verifiers reject duplicate words within one row. The Python counter's coefficients therefore cannot silently count duplicates. Lean's composition proof uses separated child choices for disjointness before summing their products.
- The frozen Lean certificate fixes C11, three base coordinates and 58 labels. The frozen Python entry points pin C11 and allow positive widths and alphabet sizes that satisfy the schema. The Phase 2 Python sources generalize to cycle sizes at least 3, with a same-cycle baseline, and flexible widths and labels. The current generator generalizes label count while retaining the C11 third-power base. Its `sep` input is symmetric and irreflexive, matching the Python rules. Generic Lean table soundness takes `sep` as a parameter, tests both within-row orientations and tests required cross-row pairs in their stated orientation.
- The frozen Lean theorem checks a strict upper separator endpoint, while the frozen Python conditions use a weak endpoint. Equality is arithmetically impossible at their pinned nonintegral rational. The Phase 2 Python sources permit equality at an exact candidate root, and the current generator has a separate equality theorem branch. Stage 1 uses the strict branch. The Stage 1 reference is the tagged v1.0.0 candidate, whereas the frozen release compared against Protti's earlier R10 count.

## Actual Stage 1 source and Python checks

- Verified all 49 entries in the emitted source manifest. The top-level, embedded, and stage handoff certificate files matched byte-for-byte. The embedded incumbent matched the independently pinned Phase 2 reference bytes. Candidate SHA-256 is `d4a0454c659a83ce8bd6c0071534d850ce712d4041a1667f0865adb0f41c2265`.
- Decoded the emitted base rows, weights, `sep` bitmasks, and all 31 imported Lean tables, including the 1,851 terminal words. Compared each trie row with the corresponding certificate row. Independently checked separation, recomputed each node's dimension and weight vector from the emitted children, and checked the terminal arithmetic, existence statement and literal record-theorem endpoints.
- Both Phase 2 command-line verifiers rejected the actual certificate with each of five isolated edits: the planned wraparound insertion, (M+1), a duplicate base vertex, a duplicate terminal word, and asymmetric `sep`. The frozen C11 and Phase 2 C9, C11 and C13 base-checker implementations also agreed on every ordered pair of single digits and five within/cross-family and range cases for each cycle.
- Tested the no-build planner on the frozen release, the actual Stage 1 project and a two-base emitted fixture. Tested the diagnostic matcher against historical Phase 1 logs, including rejection of modified diagnostics with the wrong line, reduction failure or an extra unrelated error. Historical logs are only parser fixtures.

## Commands and expected controls

The following command succeeded locally from the workspace root.

```bash
python3 -B research_workspace_shannon_phase2/audit/negative_replay.py \
  research_workspace_shannon_phase2/stage1/project \
  --certificate certificate.json \
  --certificate-sha256 d4a0454c659a83ce8bd6c0071534d850ce712d4041a1667f0865adb0f41c2265 \
  --plan
```

With the audit directory placed at `/root/shannon_phase2/audit`, run these commands inside the existing `shannon_phase2` tmux session. Run the second command after the authoritative build succeeds. The evidence directory must be new. Add `--cores` with the coordinator's CPU list if the tmux pane does not already inherit that affinity.

```bash
cd /root/shannon_phase2

python3 -B audit/negative_replay.py stage1/project \
  --certificate certificate.json \
  --certificate-sha256 d4a0454c659a83ce8bd6c0071534d850ce712d4041a1667f0865adb0f41c2265 \
  --plan

python3 -B audit/negative_replay.py stage1/project \
  --certificate certificate.json \
  --certificate-sha256 d4a0454c659a83ce8bd6c0071534d850ce712d4041a1667f0865adb0f41c2265 \
  --evidence stage1/logs/negative-replay
```

- Adjacency control replaces `1126` with `1236` at index 107 of base `v`, family 1. The new vertex decodes to `(4,2,10)` and the retained vertex `26` decodes to `(4,2,0)`. This creates one distinct adjacent pair, keeps the row cardinality, and preserves all required cross-family separations involving that row. Expected failure is the false `inside (rows i) = true` obligation at `Data.lean:86`, with Lake exit 1.
- Cardinality control increments only the `def M` literal by exactly 1. Expected failure is the false `rowWeight t30 W30 = M` obligation at `Schedule.lean:348`, with Lake exit 1. After restoration the expected exit is 0.
- The runner needs Python 3.11 or later. It seeds a single scratch project with one local `.lake/build` copy and points to the existing dependency packages. If the cache filesystem is writable, a private Linux mount namespace makes the cache read-only for each build. The guard is tested before copying. Lean source bytes are restored after each control and only affected scratch module outputs are invalidated. The evidence records source diffs, exit codes, diagnostics, canonical source hashes and canonical project build metadata. Dependency outputs are protected by the read-only mount without a dependency-wide hash or copy.

Each control now writes a separate GNU `time -v` file with user CPU time, system CPU time, and peak RSS. Use a new evidence directory for the timed replay.

The coordinator reported that both negative builds and the restored build produced the expected outcomes before timing was added. This audit did not run Lean builds, kernel replays, or remote jobs.
