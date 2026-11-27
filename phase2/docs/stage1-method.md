# Stage 1 publication outline and methods

## Publication outline

1. **Result.** State the explicit independent-set cardinality in the 213rd strong power of the eleven-cycle, the certified rational, and the strict comparison with the exact v1.0.0 construction. Credit Buys, Polak and Zuiddam for the composition framework and trace the construction through Protti R10 and the v1.0.0 extension.
2. **Representation and search.** Define the typed families, separation relation, weighted substitution DAG, and blocker sets. Explain how reverse-mode weights rank internal edits and how the restricted search produces proposals.
3. **Measured search.** Identify the replayed branch and report its accepted exchanges, separate terminal-only trials, and search timings. Attribute timings to individual commands and distinguish search timing from proof verification timing.
4. **Proof and reproduction.** Give the certificate checksum, the transcript replay order, the two solver-free verification commands, and the literal Lean results. Report the recorded build, kernel replays, axiom output, and negative controls against the final source manifest.

## Result and starting construction

Stage 1 constructs an independent set of exactly

```text
15591134491914401709869627317363574863375117262632984554863890710020185846438482471860434345982004244032787459255535682971554522191789261830834357860345096
```

vertices in the 213rd strong power of the eleven-cycle. Writing this count as M and the v1.0.0 count as B, the result is

`B^(1/213) < 5295539648669765/1000000000000000 < M^(1/213) ≤ Θ(C₁₁)`.

The constructed root increased by about 0.00001361325 and the cardinality by about 0.054771%. The final certificate retains the dimension-three base families, the 58-label separation matrix, and the 31-node substitution DAG of v1.0.0. Edits change the substitution tables at individual nodes and the terminal table. The terminal has 1,851 words, up from 1,830. [Stage 1 certificate](../stage1/candidate.json) · [Pinned v1.0.0 baseline](../baseline/BASELINE_C11.md)

## Weighted typed substitutions

At each node, a row collects generator words that produce one output label. The weight of a generator word is the product of its selected child-family cardinalities. The output-family cardinality is the sum of the generator weights, and the single terminal row gives M. Two generator cells require a separating coordinate when their output labels coincide or are marked separated. The coordinate witnesses under the child separation relation make the corresponding rectangles disjoint and pairwise nonconfusable wherever required. This allows the proof to count and certify the code through its finite tables. [Composition proof](../stage1/project/Composition.lean) · [Checked substitution tables](../stage1/project/CheckedTable.lean)

The internal search reverse-propagates integer derivatives of the terminal count through the sum-of-products recurrence. An output row with adjoint g assigns a proposed generator of weight w the score g·w. These scores prioritize edits using the current child counts and adjoints. The search gives each DAG occurrence its own table, ranks proposals across nodes, and applies at most one accepted proposal per node per round. After each tentative edit it recomputes the entire terminal count with exact integer arithmetic, keeping the edit only if the count increases. The next round recomputes scores from the updated certificate. [Internal search](../architecture/blocker_mwis.py) · [Adjoint recurrence](../architecture/prune_augment.py)

## Blocker search and rounded MILP proposals

For each eligible word on the positive child supports, bitset intersections find the existing cells with no separating coordinate. At an internal node the intersection is restricted to output rows requiring separation from the proposed row. The resulting blocker set identifies the cells that must be removed before the proposal can be added. The search groups proposals with at most two blockers. For each represented removal set it pools proposals blocked by subsets of that set, tests their mutual compatibility, and builds a greedy packing using the integer scores.

For up to six ranked neighborhoods per internal node, the script can retain a positive proposal. In the top two neighborhoods, when the pool has 2–80 cells and contains pair conflicts, a binary MILP may propose an alternative packing. Its pair constraints allow at most one cell from each incompatible pair. For score w and maximum pool score W, the objective coefficient has magnitude max(1, floor(1,000,000·w/W)), represented as a floating-point coefficient for SciPy's MILP interface. The solver has a one-second limit. The script checks pairwise compatibility of the returned subset and compares its unrounded integer score with the greedy packing. Accepted edits then pass the full exact count check described above. The transcripts record accepted edits and counts. Attribution of individual gains to solver proposals would require additional proposal-level provenance. [Blocker enumeration and MILP](../architecture/blocker_mwis.py)

The terminal pass keeps child counts fixed and uses the same at-most-two-blocker grouping with exact product weights. It tries greedy completions from up to four leading candidates per pool and applies the single best positive exchange found in each round. A zero-gain round means those explored greedy completions produced no positive exchange. Neither the terminal rounds nor the internal proposal search establish local or global optimality. [Terminal exchange implementation](../architecture/terminal_exchange.py)

## Recorded search and exact validation

The final candidate is reproduced by replaying the logs in the following order from v1.0.0. Each edit carries an exact terminal count, which the replay checks along with strict improvement.

| Pass | Accepted exchanges | Wall time |
| --- | ---: | ---: |
| [Initial internal blocker search](../measurements/stage1/mwis.jsonl) | 112 | 1.30 s |
| [Terminal exchanges on the resulting tables](../measurements/stage1/mwis-terminal.jsonl) | 39 | 1.63 s |
| [Internal polish](../measurements/stage1/mwis-polish.jsonl) | 145 | 3.32 s |
| [Terminal polish](../measurements/stage1/terminal-polish.jsonl) | 0 | 0.06 s |

The separate extended terminal-only run from v1.0.0 logged 46 exchanges over 4.28 seconds. The base-exchange and dormant-generator pruning probes recorded zero accepted improvements. The final internal polish recorded two accepted proposals in its last logged round. [Replay script](../architecture/replay_edits.py) · [Search logs and timing files](../measurements/stage1/)

A lightweight replay reproduced the final certificate's base and DAG structure, substitution tables, and exact cardinality. Both independent solver-free checkers passed against the pinned v1.0.0 count. An integer-power bracket separately confirmed that the displayed rational is the floor at 15 decimal places of the constructed root. The candidate SHA-256 is `d4a0454c659a83ce8bd6c0071534d850ce712d4041a1667f0865adb0f41c2265`, shared by both copies in the Lean project. [Bitset verifier](../verification/verify.py) · [Trie verifier](../verification/audit_verify.py)

The Stage 1 Lean source states the existence theorem with the literal count and proves the strict rational comparison through natural-number powers. The authoritative clean build took 56.62 seconds wall time. All 42 sequential kernel replays passed, with 257.99 seconds total recorded wall time. The adjacency and cardinality controls failed as intended, and the restored build passed. [Lean result](../stage1/project/Main.lean) · [Final metrics TSV](../measurements/stage1/proof/metrics.tsv) · [Raw axiom output](../measurements/stage1/proof/axioms.log) · [Negative controls](../measurements/stage1/negative/summary.json)
