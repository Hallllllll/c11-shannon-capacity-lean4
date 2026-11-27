# Stage 2 methods — context-specific labels

## Result and reference

Stage 2 expands the typed alphabet from 58 to 62 labels while retaining the Stage 1 substitution DAG, the existing base families and separation relations, and dimension 213. The terminal still has 1,851 generator words. The new certificate constructs an independent set in the 213rd strong power of the eleven-cycle of exact cardinality

```text
15591194246977457486822150367534232276123952047749162389551550971606709971094077052406055780121893311214858780147418242315382686838337835603453486452667408
```

For the Stage 1 count B and Stage 2 count M, the exact comparison is

`B^(1/213) < 5295539743955258/1000000000000000 < M^(1/213) ≤ Θ(C₁₁)`.

The constructed root increased by approximately 9.52855 × 10⁻⁸. The reference record matches the Stage 1 certificate on cycle size, dimension and exact cardinality. Its SHA-256 is `370da31a882d448b8adf71a8078e75a8b960d9904aabee34eab8a977d0a5a592`. The Stage 2 candidate SHA-256 is `65e001760895c65acd338db6a326d38dbad82eeed0bb53064642a956a9adb178`. [Stage 1 certificate](../stage1/candidate.json) · [Pinned Stage 1 reference](../stage2/incumbent.json) · [Stage 2 certificate](../stage2/candidate.json)

## Context-specific refinement

A terminal generator chooses one label at each of the four child positions. To refine position j, fix a terminal word w and compare it with every other terminal word u. Whenever some coordinate other than j already separates the pair, the comparison imposes no condition at j. Otherwise, w's replacement label must be separated from u's label at j. The script groups occurrences by their original label and the set of labels required by these comparisons. This is the terminal context used to choose substitutions. [Context enumeration](../architecture/context_refine.py)

Each new label has a nonempty output row at exactly one internal node, the selected terminal child. Its base families and its rows at every other internal node are empty. Each row generator is a word over that child's input labels. At the selected node the proposed generators must be pairwise separated by at least one coordinate. An edge from the new label to an existing label is added only if every proposed generator is separated from every generator in that existing row at the selected node. This check includes existing generators outside the positive-support search pool. The condition holds vacuously at nodes where the new row is empty. The new relation is symmetric, with a false diagonal. [Row checks and label insertion](../architecture/context_refine.py)

The script substitutes the new label at position j only in terminal words whose original label matches the source and whose required separation edges are all present. For a pair with just one word relabelled in a given pass, either another coordinate still separates the words or the computed context supplies the new edge at j. If both words are relabelled in that pass, their labels at j were equal before the change, so a different coordinate already separated them. This argument applies successively, because each pass computes contexts from the current terminal and tests relations against the existing rows, including earlier refinements. In the final certificate the four new labels are used as input symbols only in the terminal table. [Context refinement and replay](../architecture/context_refine.py) · [Final tables](../stage2/candidate.json)

## Search and recorded edits

The search enumerates generator words on positive child supports, orders them by exact rectangle cardinality, and greedily builds compatible rows. It tries several seeds, including the source row restricted to positive support, an empty seed, and source rows with individual heavy or light generators omitted. For each proposed row, the exact terminal gain is the increase in the selected child-family cardinality times the sum of the products of the other child-family cardinalities across eligible terminal words. Applying an edit recomputes M from the full DAG and checks the logged gain. The four rounds record the best proposals found by these trials. The search provides no optimality guarantee. [Search implementation](../architecture/context_refine.py)

| New label | Producing node | Terminal position (zero-based) | Source label | New row generators | Terminal substitutions |
| ---: | --- | ---: | ---: | ---: | ---: |
| 58 | n19 | 2 | 47 | 5 | 8 |
| 59 | n15 | 1 | 14 | 1 | 2 |
| 60 | n15 | 1 | 23 | 3 | 11 |
| 61 | n10 | 0 | 1 | 25 | 6 |

The context-refinement run recorded 0.75 seconds wall time and 14,776 KiB maximum resident set size. A separate preliminary refinement probe recorded zero profitable proposals across the four terminal children in 0.17 seconds. These are search measurements. [Context transcript](../measurements/stage2/stage2-context.jsonl) · [Context timing](../measurements/stage2/stage2-context.time) · [Preliminary probe](../measurements/stage2/stage2-refine.jsonl) · [Probe timing](../measurements/stage2/stage2-refine.time)

## Exact validation

A separate exploratory Python factor-pair enumeration ran locally and timed out after 90 seconds. Its partial results and timing are excluded from the reported experiments. The corrected R11 trial is recorded separately. [R11 evidence](../measurements/stage2/README.md)

Replaying all four accepted edits from the Stage 1 certificate reproduced the Stage 2 construction fields and exact M. Both independent solver-free checkers passed on the final certificate with the SHA-256-pinned Stage 1 reference. A separate integer-power check established `B·q^213 < p^213 < M·q^213 < (p+1)^213` for the displayed p/q, certifying both the strict gain and the floor at 15 decimal places. [Bitset verifier](../verification/verify.py) · [Trie verifier](../verification/audit_verify.py) · [Stage 2 reference digest](../stage2/incumbent.sha256)

The authoritative clean build took 57.70 seconds wall time. All 42 sequential kernel replays passed, with 258.32 seconds total recorded wall time. The adjacency and cardinality controls failed as intended, and the restored build passed. [Final metrics TSV](../measurements/stage2/proof/metrics.tsv) · [Raw axiom output](../measurements/stage2/proof/axioms.log) · [Negative controls](../measurements/stage2/negative/summary.json)
