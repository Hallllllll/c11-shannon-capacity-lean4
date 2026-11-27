# Stage 2 independent audit

Stage 2 passed both Python verifiers and independent decoding of the emitted Lean project. At dimension 213, the verified integer cardinality is

```text
15591194246977457486822150367534232276123952047749162389551550971606709971094077052406055780121893311214858780147418242315382686838337835603453486452667408
```

The cardinality is approximately 0.0003832631% above Stage 1 at the same dimension. The pinned Stage 1 root is approximately `5.295539648669765555`; the candidate root is approximately `5.295539743955258136`. Exact integer powers verify that `5295539743955258/1000000000000000` lies strictly between them and is the candidate root rounded down at 15 decimal places.

## Provenance and source audit

- The finalizer candidate, top-level project certificate, and embedded certificate are byte-identical, with SHA-256 `65e001760895c65acd338db6a326d38dbad82eeed0bb53064642a956a9adb178`. The separate and embedded incumbent match byte-for-byte, and recomputing SHA-256 gives the supplied pin `370da31a882d448b8adf71a8078e5a8b960d9904aabee34eab8a977d0a5a592`. Its cycle, dimension and exact cardinality independently match the audited Stage 1 candidate.
- All 49 generated manifest entries and all nine frozen definition/toolchain hashes passed. The emitted project has `A := Fin 62`, 62 Boolean separator masks represented as natural numbers, and 62 base rows. The checker recovers the declared separator by testing each label bit. All four additional base rows are empty. The Stage 1 separator is exactly the top-left 58-by-58 block of the Stage 2 separator.
- Independently decoded all 31 imported Lean tries and all 31 DAG nodes. Matched input rows, weight literals, table words, schedule children and node dimensions with the certificate. Rechecked within-family and required cross-family separations. The 1,851-word terminal row replaces 24 Stage 1 words with 24 new words. The DAG structure and every old internal row's word set agree with Stage 1.
- The statement of `comparison_bound` at `Main.lean:56` gives the literal Stage 1 cardinality and degree, the exact separator, and the literal Stage 2 cardinality and degree. The proof uses the two exact integer comparisons and concludes the candidate root is at most `theta 11`. The existence theorem names the exact Stage 2 size in `Power 11 213`. The file includes axiom print directives. This audit checked the source and exact arithmetic, with kernel and axiom replay handled by the coordinator.

## New labels

| Internal node | Output label | Words in row | Recomputed weight | Occurrences in terminal words |
| --- | ---: | ---: | ---: | ---: |
| `n19` | 58 | 5 | 183910201356072 | 8 |
| `n15` | 59 | 1 | 1089048628502486595 | 2 |
| `n15` | 60 | 3 | 708024248920199476749 | 11 |
| `n10` | 61 | 25 | 10086674136033804344061599364721327739217360225921142041 | 6 |

Each new row has positive weight and is used by the terminal. Zeroing each one individually in the independent count replay strictly lowers the Stage 2 total. Both Python verifiers rejected the two planned JSON mutations below, alphabet index 62, a duplicate word in new row 60, an asymmetric separator involving the new labels, an incorrect incumbent hash and a candidate tied with Stage 1.

## Negative build plans

The hash-pinned planner succeeded from the local workspace root.

```bash
python3 -B research_workspace_shannon_phase2/audit/negative_replay.py \
  research_workspace_shannon_phase2/stage2/project \
  --certificate certificate.json \
  --certificate-sha256 65e001760895c65acd338db6a326d38dbad82eeed0bb53064642a956a9adb178 \
  --plan
```

- Adjacency control replaces `1126` with `1236` at zero-based index 107 in base `v`, family 1. The new vertex `(4,2,10)` conflicts by one wraparound edge with the retained vertex `26 = (4,2,0)`. The mutation introduces exactly one within-row adjacency while preserving cardinality, uniqueness, range and required cross-family separation. Expected diagnostic is a false `inside (rows i) = true` at `Data.lean:90`, Lake exit 1.
- Cardinality control increments the sole `def M` literal by 1. Expected diagnostic is a false `rowWeight t30 W30 = M` at `Schedule.lean:348`, Lake exit 1. The restored build should exit 0. The timed runner writes separate `.log`, `.exit`, and GNU `.time` files for all three builds.

This audit ran no Lean builds or remote jobs.
