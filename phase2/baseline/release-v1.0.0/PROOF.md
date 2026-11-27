# A Kernel-Verified Lower Bound for the Shannon Capacity of $C_{11}$

## 1. Main Result

Let $C_{11}$ denote the cycle graph on $\mathbb{Z}/11\mathbb{Z}$ with edges between vertices at difference $\pm 1 \pmod{11}$. For $d \ge 1$, the $d$-th strong power $C_{11}^{\boxtimes d}$ has vertex set $(\mathbb{Z}/11\mathbb{Z})^d$, and two distinct words $x, y \in (\mathbb{Z}/11\mathbb{Z})^d$ are adjacent whenever $x_i - y_i \in \{0, \pm 1\} \pmod{11}$ for every coordinate $i \in \{1, \dots, d\}$. Writing $\alpha(G)$ for the independence number of a finite simple graph $G$, the Shannon capacity of $C_{11}$ is

$$\Theta(C_{11}) = \sup_{d \ge 1} \alpha(C_{11}^{\boxtimes d})^{1/d}.$$

**Theorem 1.** The strong power $C_{11}^{\boxtimes 213}$ contains an independent set of exact cardinality

$$M = 15582599747725938556497387007339123693403494682504054348610751383542277727755627434157080590458611172608390494998068584563458916101473230372692587835786446$$

(155 decimal digits). Consequently,

$$\Theta(C_{11}) \ge M^{1/213} > \frac{5295526035422003}{10^{15}} = 5.295526035422003.$$

The exact decimal floor to 26 places of $M^{1/213}$ is `5.29552603542200373184948720`.

In the same dimension $d = 213$, Protti's September 2026 R10 construction achieves

$$M_{\mathrm{R10}} = 15582586090557143524934051605443136904729933830494234387625652511238161574916839372123149750083049477381054551299577047578167518160385837117810087560279395,$$

with exact decimal floor to 26 places `5.29552601363234366285175559`. The present construction strictly improves $M_{\mathrm{R10}}$ by

$$\Delta M = M - M_{\mathrm{R10}} = 13657168795031563335401895986788673560852009819960985098872304116152838788062033930840375561695227335943698491536985291397941087393254882500275507051$$

(149 decimal digits), increasing the 213th root by approximately $2.1789660069 \times 10^{-8}$ and satisfying the exact natural-number interpolation

$$M_{\mathrm{R10}} \cdot (10^{15})^{213} < 5295526035422003^{213} < M \cdot (10^{15})^{213}.$$

The public-source search on 27 November 2026 found Protti R10 to be the strongest previous construction. The portable certificate is frozen in [certificates/c11.json](certificates/c11.json) (83,186 bytes, SHA-256 `25a66e4ceb5584fa8a6bbde585213fe0e94c6b384e8a042798d639288fd808a2`). The complete formal proof in Lean 4.36.0 and Mathlib v4.36.0 starts at [Main.lean](Main.lean) and uses kernel reduction (`decide`) with only the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## 2. Historical Context and Public Baseline

Public lower bounds for $\Theta(C_{11})$ audited on 2026-11-27 progress from small explicit codes to layered rectangle products.

| Construction | Dimension $d$ | Exact root or lower endpoint | Reference |
|---|---:|---|---|
| Classical cube code | $3$ | $148^{1/3} \approx 5.28957247269420\ldots$ | Classical $C_{11}^{\boxtimes 3}$ packing |
| Itty–Rosin–Carstensen–Reichman (Jul 2026) | $6$ | $21909^{1/6} > 5.28977369\ldots$ | [arXiv:2607.21517v2](https://arxiv.org/html/2607.21517v2) |
| Buys–Polak–Zuiddam (Aug 2026) | $207$ | $M_{\mathrm{BPZ}}^{1/207} > 5.295492315784620$ | [spectra-research/shannon-capacity-lean](https://github.com/spectra-research/shannon-capacity-lean) |
| Protti R10 v0.5.0 (Sep 2026) | $213$ | $M_{\mathrm{R10}}^{1/213} > 5.295526013632343662$ | [matthewprotti/c11-shannon-capacity-lower-bound](https://github.com/matthewprotti/c11-shannon-capacity-lower-bound/releases/tag/v0.5.0) |
| **This work** | **$213$** | **$M^{1/213} > 5.295526035422003731$** | [certificates/c11.json](certificates/c11.json), [Main.lean](Main.lean) |

The pinned R10 formal source and the original input digests are available locally. [R10 Lean source](baseline/protti-c11.lean.txt) · [Source manifest](baseline/SOURCES.tsv)

## 3. Geometric Rectangle Products and 58-Label Separation

### 3.1 Realizations and Substitution Tables

Following the layered family framework of Buys, Polak, and Zuiddam (BPZ), fix a finite label alphabet $A$ equipped with a symmetric, irreflexive separation relation $\mathrm{sep} \subseteq A \times A$. A **realization** of $(A, \mathrm{sep})$ in $C_{11}^{\boxtimes d}$ assigns to each label $a \in A$ a finite subset $F_a \subseteq V(C_{11}^{\boxtimes d})$ such that

1. Every $F_a$ is an independent set in $C_{11}^{\boxtimes d}$.
2. Whenever $\mathrm{sep}(a, b)$ holds, no vertex $u \in F_a$ is equal or adjacent to any vertex $v \in F_b$ in $C_{11}^{\boxtimes d}$.

Write $w(a) = |F_a|$ for the weight vector of the realization.

Given $q$ child realizations $F^{(1)}, \dots, F^{(q)}$ in strong powers $C_{11}^{\boxtimes d_1}, \dots, C_{11}^{\boxtimes d_q}$ with weight vectors $w_1, \dots, w_q$, a **$q$-ary substitution table** assigns to each output label $a \in A$ a finite set of label tuples $T_a \subseteq A^q$ satisfying two conditions.

1. **Internal separation.** For every $a \in A$ and any two distinct tuples $x, y \in T_a$, there exists an index $i \in \{1, \dots, q\}$ with $\mathrm{sep}(x_i, y_i)$.
2. **Cross separation.** Whenever $\mathrm{sep}(a, b)$ holds, every $x \in T_a$ and $y \in T_b$ satisfy $\mathrm{sep}(x_i, y_i)$ for at least one index $i \in \{1, \dots, q\}$.

For each tuple $x = (x_1, \dots, x_q) \in A^q$, form the geometric rectangle product

$$R(x) = F^{(1)}_{x_1} \times \cdots \times F^{(q)}_{x_q} \subseteq V(C_{11}^{\boxtimes D}), \qquad D = \sum_{i=1}^q d_i,$$

where tuples of coordinates are flattened canonically into $(\mathbb{Z}/11\mathbb{Z})^D$. Each rectangle $R(x)$ is an independent set of size $\prod_{i=1}^q w_i(x_i)$. Whenever $x$ and $y$ are separated in some coordinate $i$, the realizations $F^{(i)}_{x_i}$ and $F^{(i)}_{y_i}$ are disjoint and have no edges between them, so $R(x)$ and $R(y)$ are disjoint and have no edges between them in $C_{11}^{\boxtimes D}$. Consequently, setting

$$F'_a = \bigsqcup_{x \in T_a} R(x)$$

produces a valid realization of $(A, \mathrm{sep})$ in $C_{11}^{\boxtimes D}$ whose exact weight vector satisfies the polynomial recurrence

$$w'(a) = \sum_{x \in T_a} \prod_{i=1}^q w_i(x_i).$$

At the root node, a **terminal code** is a single list $K \subseteq A^q$ of pairwise-separated tuples. Taking $\bigsqcup_{x \in K} R(x)$ yields an independent set in $C_{11}^{\boxtimes D}$ of exact cardinality

$$M = \sum_{x \in K} \prod_{i=1}^q w_i(x_i) \le \alpha(C_{11}^{\boxtimes D}).$$

In Lean, these steps are formalized generically in [ShannonBounds/Layered.lean](ShannonBounds/Layered.lean) (`Realisation.multiSubst`, `le_indepNum_multiCode`, `shannonCapacity_ge_multiCode`) and wrapped with prefix-trie reflection in [CheckedTable.lean](CheckedTable.lean) and [Composition.lean](Composition.lean).

### 3.2 Base Realization in $C_{11}^{\boxtimes 3}$ and the 58-Label Alphabet

The base realization in $C_{11}^{\boxtimes 3}$ starts from the Protti R6/R10 decomposition of the 148-word independent set $I$ and companion 148-word set $X$ (with three witness pairs) into seven coarse families indexed by `BNADOHV` of sizes $(145, 142, 3, 3, 3, 3, 3)$, totaling 302 family memberships. Each word in a coarse family $c \in \{0, \dots, 6\}$ is further classified by its 7-bit closed-neighborhood incidence mask $m \in \{0, \dots, 127\}$ recording which coarse families contain a vertex equal or adjacent to it in $C_{11}^{\boxtimes 3}$.

This refinement yields $|A| = 58$ typed labels $(c_a, m_a)$ indexed by `Fin 58` in [Data.lean](Data.lean) and [certificates/c11.json](certificates/c11.json). Two typed labels $a = (c_a, m_a)$ and $b = (c_b, m_b)$ are separated in the 58×58 relation `sep` whenever

$$(c_a = c_b \land m_a \neq m_b) \;\lor\; \neg\mathrm{bit}(m_a, c_b) \;\lor\; \neg\mathrm{bit}(m_b, c_a).$$

The resulting relation `sep` is symmetric and irreflexive, with 1,441 separated unordered pairs out of $\binom{58}{2} = 1{,}653$.

Vertices in $C_{11}^{\boxtimes 3}$ are encoded as integers $u \in [0, 1331)$ with base-11 digits in least-significant-first order $(u \bmod 11,\; \lfloor u/11 \rfloor \bmod 11,\; \lfloor u/121 \rfloor \bmod 11)$. In the base realization `v`, exactly 9 of the 58 labels are nonempty, accounting for all 302 memberships. Some words belong to multiple families.

| Label | 1 | 3 | 5 | 9 | 17 | 23 | 39 | 49 | 57 | Total |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Base words in $C_{11}^{\boxtimes 3}$ | 127 | 9 | 9 | 142 | 3 | 3 | 3 | 3 | 3 | **302** |

Each of the nine nonempty rows is internally independent. All pairs of rows marked by `sep` are verified to be disjoint and mutually nonadjacent in [CheckedBase.lean](CheckedBase.lean) and [Data.lean](Data.lean).

## 4. Schedule Derivation and New Typed Additions

The heterogeneous schedule is a 31-node directed acyclic graph `n1` through `n31` over the single 3-coordinate base `v` (32 nodes including `v`), preserving the exact DAG topology of Protti's R6/R10 construction in dimension $d = 213$. Across all 31 tables, the frozen certificate contains 5,664 total generator occurrences (3,834 inner tuples across `n1`–`n30` plus 1,830 terminal words at `n31`). The four top-level children entering the terminal node `n31` have dimensions

$$d(n_{10}) = 78, \qquad d(n_{15}) = 30, \qquad d(n_{19}) = 21, \qquad d(n_{30}) = 84, \qquad 78 + 30 + 21 + 84 = 213.$$

Because every node weight is a polynomial with nonnegative coefficients in its children's weights, adjoining a supported tuple to any internal table row that preserves internal and cross separation under the 58-label relation strictly increases that row's weight and propagates monotonically to the root. Using [lifting/augment.py](lifting/augment.py) in `typed` mode (wall time 0.27 s, peak RSS 19,820 KiB, [measurements/augment-typed.time](measurements/augment-typed.time)), we tested all positive-weight supported tuples in descending rectangle-size order against every row of the 31 tables.

Relative to Protti's R10 typed schedule, 28 internal nodes (`n1`–`n9`, `n11`–`n29`) receive zero additions, while three nodes receive strictly new separated tuples ([measurements/augment-typed.rows](measurements/augment-typed.rows)).

### 4.1 Inner Additions at `n10` and `n30` ($10 + 7 = 17$ Tuples)

1. **Node `n10`** ($d = 78$, children `(n3, n6, n9)` of dimensions $21 + 30 + 27 = 78$) gains **10** new tuples across three output rows.
   - Row 1 (4 tuples) `(46, 46, 15)`, `(46, 15, 46)`, `(46, 11, 46)`, `(46, 46, 11)`
   - Row 2 (3 tuples) `(9, 46, 46)`, `(46, 46, 9)`, `(46, 9, 46)`
   - Row 9 (3 tuples) `(2, 9, 46)`, `(2, 23, 46)`, `(46, 2, 47)`

2. **Node `n30`** ($d = 84$, children `(n24, n26, n29)` of dimensions $36 + 30 + 18 = 84$) gains **7** new tuples across four output rows.
   - Row 1 (1 tuple) `(14, 46, 46)`
   - Row 2 (3 tuples) `(46, 46, 9)`, `(14, 46, 15)`, `(14, 46, 11)`
   - Row 11 (2 tuples) `(9, 46, 2)`, `(23, 46, 2)`
   - Row 51 (1 tuple) `(9, 46, 46)`

### 4.2 Terminal Additions at `n31` ($262$ New Words, $1{,}830$ Total)

At the terminal node `n31` ($d = 213$, children `(n10, n15, n19, n30)`), Protti's R10 terminal code contains 1,568 quadruples. Under the 58-label separation relation and the enriched supports of `n10` and `n30`, **262** additional pairwise-separated quadruples are adjoined, yielding a terminal code $K$ of **1,830** quadruples.

### 4.3 Ablation and Mechanism

The [eight exact recomputations](measurements/ablation.tsv) switch each of the three edits on and off.

- **Terminal additions alone (unchanged R10 children)** yields exactly $M_{\mathrm{R10}}$, since every one of the 262 added terminal quadruples has zero weight under the original R10 child supports.
- **Internal augmentations alone (`n10` and `n30` with the original 1,568-word R10 terminal)** captures approximately 96.8% of the total gain $\Delta M$. Each individual internal edit (`n10` alone and `n30` alone) strictly improves $M_{\mathrm{R10}}$ even before modifying the terminal code.
- **Combined inner and terminal edits** activate the 262 newly supported terminal quadruples and deliver the remaining ~3.2% of $\Delta M$.

## 5. Exact Cardinality Sum and Root Comparison

Evaluating the exact polynomial recurrences bottom-up across `n1`–`n30` and summing the 1,830 rectangle products at `n31` produces

$$M = \sum_{(x_0, x_1, x_2, x_3) \in K} w_{n_{10}}(x_0)\, w_{n_{15}}(x_1)\, w_{n_{19}}(x_2)\, w_{n_{30}}(x_3) = 15582599747725938556497387007339123693403494682504054348610751383542277727755627434157080590458611172608390494998068584563458916101473230372692587835786446.$$

In [Main.lean](Main.lean), the rational threshold $L = \mathrm{num}/\mathrm{den}$ with $\mathrm{num} = 5295526035422003$ and $\mathrm{den} = 10^{15}$ is certified purely in $\mathbb{N}$ via `integer_comparison` (`by decide`):

$$M_{\mathrm{R10}} \cdot \mathrm{den}^{213} < \mathrm{num}^{213} < M \cdot \mathrm{den}^{213}.$$

The lemma `interpolate` lifts this natural-number inequality to real powers, proving `record_bound`:

$$M_{\mathrm{R10}}^{1/213} < \frac{5295526035422003}{10^{15}} \le \Theta(C_{11}).$$

## 6. Formal Verification and Independent Checks

From the repository root, use Python 3.10 or later and the pinned Lean toolchain.
[Regeneration script](scripts/regenerate.sh) · [CI workflow](.github/workflows/verify.yml)

```bash
bash scripts/regenerate.sh
python3 -B verify.py certificates/c11.json
python3 -B audit_verify.py certificates/c11.json
lake exe cache get
lake build
```

On Ubuntu, `bash scripts/check-lean-modules.sh` verifies the source manifest and
replays all 20 modules. The regeneration script checks the pinned source digests,
reproduces the typed augmentation, and generates the certificate, Lean code
tables, schedule, and ablation TSV in a temporary directory. It compares every
generated output with the committed file byte-for-byte.

The v1.0.0 release transcript indexes each retained original log and identifies
path redactions. Download both assets and run `sha256sum -c SHA256SUMS` in the
download directory. The measurements below describe the research verification
runs. [Verification transcript](https://github.com/Hallllllll/c11-shannon-capacity-lean4/releases/download/v1.0.0/c11-v1.0.0-raw-verification.log) · [SHA256SUMS](https://github.com/Hallllllll/c11-shannon-capacity-lean4/releases/download/v1.0.0/SHA256SUMS)


### 6.1 Hardware and Toolchain Pins

The clean build, module replays, negative builds, release verifier timings and search benchmarks ran on the same host ([measurements/server.txt](measurements/server.txt)).

- **CPU** AMD EPYC 7513 32-Core Processor (1 socket, 32 cores, 64 hardware threads, 4 NUMA nodes)
- **Memory** 98,804,584 kB (~94.2 GiB) RAM, 8,388,604 kB swap
- **OS / Kernel** Ubuntu 24.04.4 LTS, Linux `7.0.0-42-generic` `x86_64`
- **Lean 4** `leanprover/lean4:v4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Release)
- **Mathlib 4** `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, pinned in [lake-manifest.json](lake-manifest.json))
- **Upstream `ShannonBounds` provenance** Ported from `spectra-research/shannon-capacity-lean` commit `aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65` (originally Lean/Mathlib v4.32.2) to v4.36.0 with updated binder names and the `shannonCapacity_ge_multiCode` corollary ([NOTICE](NOTICE))

### 6.2 Independent Python Verifiers

Two independently written Python 3 verifiers check [certificates/c11.json](certificates/c11.json) against hardcoded Protti R10 incumbent constants and the target threshold.

| Verifier | Algorithm | Wall time | User CPU | Max RSS | Exit | Timing |
|---|---|---:|---:|---:|---:|---|
| [verify.py](verify.py) | Coordinate bitsets and inverted masks | 0.75 s | 0.75 s | 13,732 KiB | 0 | [verify.time](measurements/release-verify.time) |
| [audit_verify.py](audit_verify.py) | Prefix tries and sparse polynomial evaluation | 0.08 s | 0.08 s | 15,212 KiB | 0 | [audit_verify.time](measurements/release-audit_verify.time) |

### 6.3 Clean Lean Build and Verbatim `#print axioms`

The clean project build reused the Mathlib cache and ran on four pinned cores. The command `taskset -c 12-15 lake build` exited `0` ([measurements/final/build.time](measurements/final/build.time), [measurements/final/build.exit](measurements/final/build.exit)).

- **Wall time** `0:59.80` (59.80 s)
- **CPU time** 108.77 s user, 11.18 s system (200% CPU)
- **Max RSS** 3,645,476 KiB (~3.48 GiB)
- **Source manifest** All 20 Lean source files hashed and verified in [measurements/final/sources.sha256](measurements/final/sources.sha256)

Verbatim `#print axioms` output ([measurements/final/axioms.log](measurements/final/axioms.log), wall `0:01.94`, user `1.10 s`, system `0.86 s`, max RSS `2,604,288 KiB`, exit `0`, [measurements/final/axioms.time](measurements/final/axioms.time)):

```text
'OddCycle.Certificate.exists_code' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddCycle.Certificate.independence' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddCycle.Certificate.record_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The exact comparison and all finite separation tests reduce in the Lean kernel. The source scan covered each project module.

### 6.4 Per-Module `leanchecker` Verification (20/20 Modules)

Every one of the 20 Lean modules was independently replayed with `lake env leanchecker --verbose` ([measurements/final/metrics.tsv](measurements/final/metrics.tsv)). All 20 replays exited `0`.

| Module | Wall time | User CPU (s) | System CPU (s) | Max RSS (KiB) | Exit |
|---|---:|---:|---:|---:|---:|
| `ShannonBounds.Defs` | 0:05.61 | 1.21 | 4.40 | 2,296,288 | 0 |
| `ShannonBounds.Lift` | 0:05.48 | 1.18 | 4.30 | 1,624,208 | 0 |
| `ShannonBounds.Flatten` | 0:05.51 | 1.15 | 4.36 | 2,297,792 | 0 |
| `ShannonBounds.Layered` | 0:05.52 | 1.22 | 4.31 | 2,295,424 | 0 |
| `Spec` | 0:05.58 | 1.18 | 4.41 | 2,301,536 | 0 |
| `CheckedBase` | 0:05.57 | 1.18 | 4.40 | 2,310,968 | 0 |
| `Data` | 0:13.83 | 9.35 | 4.49 | 3,319,096 | 0 |
| `CheckedTable` | 0:05.66 | 1.20 | 4.47 | 2,299,476 | 0 |
| `Composition` | 0:05.64 | 1.19 | 4.46 | 2,299,776 | 0 |
| `CodeTables.Part1` | 0:06.55 | 2.06 | 4.50 | 2,376,644 | 0 |
| `CodeTables.Part2` | 0:06.86 | 2.43 | 4.44 | 2,438,932 | 0 |
| `CodeTables.Part3` | 0:06.96 | 2.50 | 4.46 | 2,437,916 | 0 |
| `CodeTables.Part4` | 0:06.84 | 2.42 | 4.43 | 2,417,528 | 0 |
| `CodeTables.Part5` | 0:06.53 | 2.12 | 4.42 | 2,384,156 | 0 |
| `CodeTables.Part6` | 0:06.18 | 1.82 | 4.37 | 2,374,060 | 0 |
| `CodeTables.Part7` | 0:06.69 | 2.29 | 4.41 | 2,435,376 | 0 |
| `CodeTables.Part8` | 0:06.31 | 1.97 | 4.35 | 2,473,048 | 0 |
| `CodeTables.Part9` | 0:07.03 | 2.61 | 4.43 | 2,608,256 | 0 |
| `Schedule` | 0:11.27 | 6.74 | 4.53 | 2,393,164 | 0 |
| `Main` | 0:05.55 | 1.13 | 4.43 | 2,309,424 | 0 |

### 6.5 Negative Control Tests

In a separate copy of the project, each corrupted build failed in the intended proof. Restoring the two source files gave an identical manifest and a successful build.

| Isolated test | Checked proposition | Wall s | User s | System s | Peak RSS KiB | Exit |
|---|---|---:|---:|---:|---:|---:|
| Change encoded vertex 26 to 27, adjacent to 28 in the same row | Base independence | 10.35 | 10.09 | 2.19 | 3,071,556 | 1 |
| Replace $M$ by $M+1$ | Terminal weight equality | 29.74 | 37.43 | 3.15 | 3,637,240 | 1 |
| Restore sources and force the changed schedule and final theorem to rebuild | Restored project | 13.72 | 17.54 | 2.07 | 2,795,056 | 0 |

The cross-family auditor also decoded the Lean tables, checked all 31 substitution nodes against the JSON, reconstructed Protti's original integer count, and tested seven malformed JSON certificates against each independent Python verifier.

## 7. Search Discoveries, Null Routes, and Limitations

### 7.1 Recorded Search Findings

Several alternative search routes were tested alongside the winning 58-label typed augmentation.

1. **Coarse 7-label augmentation** ([measurements/augment-coarse.rows](measurements/augment-coarse.rows), wall 0.05 s) produced a 155-digit count `15575655426175670...`, below Protti R10, and the tested seven-label edits yielded no gain in its terminal count.
2. **Per-leaf base cube reassignment** ([lifting/typed_geometry.py](lifting/typed_geometry.py), [measurements/typed-geometry.log](measurements/typed-geometry.log), wall 1.67 s) yielded `best_gain = 0`.
3. **Occurrence-level swapping on the coarse schedule** ([measurements/occurrence.log](measurements/occurrence.log)) accepted `0` steps.
4. **Base $C_{11}^{\boxtimes 3}$ gadget and SAT search** recovered the published profile `(148, 3, 148, 142, 3, 3)` with no strict gadget gain. The direct search for 149 words in $C_{11}^{\boxtimes 3}$ (199,650 variables, 786,753 clauses, anchored at vertex 0) was interrupted after the recursive search succeeded. Two prefix branches returned UNSAT. Global feasibility remains open in this run.
5. **Terminal-only neighborhood exchanges on fixed R10.** After three search passes, the strongest verified terminal-only result had 213th-root floor `5.295526013704099`. [Pass 3 certificate and exact comparison](search/results/r10-terminal-edit-3.json)

### 7.2 Limitations

- The construction establishes a lower bound on $\Theta(C_{11})$ and leaves the Lovász $\vartheta(C_{11})$ upper bound unchanged.
- The schedule retains Protti's 31-node $d = 213$ DAG and the same three-coordinate base with 302 memberships across nine nonempty families. Larger gains may require deeper heterogeneous schedules, improved base families in $C_{11}^{\boxtimes 3}$ or $C_{11}^{\boxtimes 4}$, or joint re-optimization across all 31 tables.
- All comparisons against public literature reflect the public audit conducted on 2026-11-27.

### 7.3 Workflow and Model Provenance

GPT-6.2 Astra at ultra reasoning effort coordinated the run, found the internal-table augmentation and integrated the proof. GPT-6.2 Astra at high effort contributed the generic Lean proof components. GPT-6.2 Sol at low effort scouted the public baseline, implemented the two Python checkers and prepared the base data. DeepSeek V4.1 Flash 1017 at max effort ran the C++/OpenMP search, SAT experiments and scaling benchmarks. Gemini 4 Neon independently audited the proof and negative controls at high effort and edited the manuscript at medium effort. The coordinator reproduced the final build and all module replays.

## 8. References

1. C. E. Shannon, *The zero error capacity of a noisy channel*, IRE Trans. Inform. Theory **2** (1956), no. 3, 8–19.
2. L. D. Baumert, R. J. McEliece, E. Rodemich, H. C. Rumsey Jr., R. Stanley, and H. Taylor (BMRRST), *A combinatorial packing problem*, Computers in Algebra and Number Theory, SIAM-AMS Proceedings, Vol. IV (1971), 97–108. [PDF](https://math.mit.edu/~rstan/pubs/pubfiles/17.pdf)
3. L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory **25** (1979), no. 1, 1–7.
4. S. C. Polak and A. Schrijver, *New lower bound on the Shannon capacity of $C_7$ from circular graphs*, Inform. Process. Lett. **143** (2019), 37–40. [arXiv:1808.07438](https://arxiv.org/abs/1808.07438)
5. Nathaniel Itty, Christopher D. Rosin, Chase Carstensen, and Daniel Reichman, *Improved lower bounds for the Shannon capacity of odd cycles*, July 2026. [arXiv:2607.21517v2](https://arxiv.org/html/2607.21517v2)
6. Yu Gao, *A Recursive Construction Improving the Lower Bound on the Shannon Capacity of $C_7$*, July 2026. [arXiv:2607.27869](https://arxiv.org/abs/2607.27869)
7. Pjotr Buys, Sven Polak, and Jeroen Zuiddam, *Lean-verified lower bounds for the Shannon capacity of odd cycles*, 31 July 2026, with updated constructions in the August repository. [Preprint](https://arxiv.org/abs/2607.29681) · [Pinned repository](https://github.com/spectra-research/shannon-capacity-lean/tree/aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65)
8. M. Protti, *C11 Shannon capacity lower bound (R10, v0.5.0)*, September 2026. [Release v0.5.0](https://github.com/matthewprotti/c11-shannon-capacity-lower-bound/releases/tag/v0.5.0)
