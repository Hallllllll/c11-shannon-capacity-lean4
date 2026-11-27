# A kernel-verified lower bound for the Shannon capacity of the 11-cycle

The [Phase 2 results](phase2/README.md) give the stronger bounds $\Theta(C_{11})>5.295539743955258$ and $\Theta(C_{13})>6.302931318599290$. The $C_9$ construction ties the classical lower bound. The [Phase 2 proof report](phase2/PROOF.md) includes the exact cardinalities, Lean kernel replays, and reproduction commands. The original C11 v1.0.0 construction is documented below.

An explicitly constructed independent set of size $M$ in the 213rd strong power of $C_{11}$ gives

$$\Theta(C_{11})\ge M^{1/213}>5295526035422003/10^{15}.$$

The exact cardinality is

```text
15582599747725938556497387007339123693403494682504054348610751383542277727755627434157080590458611172608390494998068584563458916101473230372692587835786446
```

The 213th root begins `5.29552603542200373184948720…`. Matthew Protti’s R10 construction in the same dimension gives `5.29552601363234366285175559…`, the strongest public bound found in our search on 27 November 2026. The gain in the root is approximately $2.179\times 10^{-8}$. Lean compares the exact integers and proves that the displayed rational strictly exceeds the old radical. [Protti R10 v0.5.0](https://github.com/matthewprotti/c11-shannon-capacity-lower-bound/releases/tag/v0.5.0) · [Theorem in Lean](Main.lean)

Two changes to the R10 substitution tables add 10 tuples at node 10 and 7 at node 30. These 17 additions give positive weight to 262 additional terminal words. The resulting terminal has 1,830 words. A general rectangle-product theorem proves independence under substitution, so verification uses the finite base and compatibility tables without expanding the 155-digit number of codewords. [Mathematical proof, construction and attribution](PROOF.md)

## Reproduce the result

Run the following from the repository root on Linux with Python 3.10 or later, Bash, GNU coreutils and Elan. Lean 4.36.0 and the Mathlib revision are pinned in this repository.

```bash
python3 -I -B verify.py certificates/c11.json
python3 -I -B audit_verify.py certificates/c11.json
bash scripts/regenerate.sh
lake exe cache get
lake build
lake env lean Main.lean
bash scripts/check-lean-modules.sh
```

The two solver-free Python verifiers use different algorithms. Both recover the dimension and exact cardinality above. Regeneration from the pinned public inputs reproduces the certificate byte-for-byte, SHA-256 `25a66e4ceb5584fa8a6bbde585213fe0e94c6b384e8a042798d639288fd808a2`. [Certificate](certificates/c11.json) · [Pinned input manifest](baseline/SOURCES.tsv)

## Kernel verification

The original clean project build on an AMD EPYC 7513 with cached Mathlib dependencies finished in 59.80 seconds, using 108.77 user CPU seconds, 11.18 system CPU seconds and 3,645,476 KiB peak RSS. Altering one coordinate to create an adjacent pair and inflating $M$ by one each caused a build failure. The restored build passed. [Raw verification transcript](https://github.com/Hallllllll/c11-shannon-capacity-lean4/releases/download/v1.0.0/c11-v1.0.0-raw-verification.log) · [Checksum](https://github.com/Hallllllll/c11-shannon-capacity-lean4/releases/download/v1.0.0/SHA256SUMS)

The three `#print axioms` commands produced these lines verbatim.

```text
'OddCycle.Certificate.exists_code' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddCycle.Certificate.independence' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddCycle.Certificate.record_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Each project module was separately replayed by `leanchecker`. Wall, user and system CPU times below are seconds. Peak resident memory is measured in KiB. [Machine-readable measurements](measurements/final/metrics.tsv)

| Module | Wall s | User s | System s | Peak RSS KiB | Exit |
|---|---:|---:|---:|---:|---:|
| `ShannonBounds.Defs` | 5.61 | 1.21 | 4.40 | 2,296,288 | 0 |
| `ShannonBounds.Lift` | 5.48 | 1.18 | 4.30 | 1,624,208 | 0 |
| `ShannonBounds.Flatten` | 5.51 | 1.15 | 4.36 | 2,297,792 | 0 |
| `ShannonBounds.Layered` | 5.52 | 1.22 | 4.31 | 2,295,424 | 0 |
| `Spec` | 5.58 | 1.18 | 4.41 | 2,301,536 | 0 |
| `CheckedBase` | 5.57 | 1.18 | 4.40 | 2,310,968 | 0 |
| `Data` | 13.83 | 9.35 | 4.49 | 3,319,096 | 0 |
| `CheckedTable` | 5.66 | 1.20 | 4.47 | 2,299,476 | 0 |
| `Composition` | 5.64 | 1.19 | 4.46 | 2,299,776 | 0 |
| `CodeTables.Part1` | 6.55 | 2.06 | 4.50 | 2,376,644 | 0 |
| `CodeTables.Part2` | 6.86 | 2.43 | 4.44 | 2,438,932 | 0 |
| `CodeTables.Part3` | 6.96 | 2.50 | 4.46 | 2,437,916 | 0 |
| `CodeTables.Part4` | 6.84 | 2.42 | 4.43 | 2,417,528 | 0 |
| `CodeTables.Part5` | 6.53 | 2.12 | 4.42 | 2,384,156 | 0 |
| `CodeTables.Part6` | 6.18 | 1.82 | 4.37 | 2,374,060 | 0 |
| `CodeTables.Part7` | 6.69 | 2.29 | 4.41 | 2,435,376 | 0 |
| `CodeTables.Part8` | 6.31 | 1.97 | 4.35 | 2,473,048 | 0 |
| `CodeTables.Part9` | 7.03 | 2.61 | 4.43 | 2,608,256 | 0 |
| `Schedule` | 11.27 | 6.74 | 4.53 | 2,393,164 | 0 |
| `Main` | 5.55 | 1.13 | 4.43 | 2,309,424 | 0 |

## Attribution and AI disclosure

The generic Lean framework is ported from Pjotr Buys, Sven Polak and Jeroen Zuiddam. Matthew Protti supplied the R10 starting construction. Upstream attribution and license notices are retained. [NOTICE](NOTICE) · [Apache-2.0 license](LICENSE) · [Citation metadata](CITATION.cff) · [Zenodo DOI for v1.0.0](https://doi.org/10.5281/zenodo.24587935)

GPT-6.2 Astra at ultra reasoning effort coordinated the run, found the internal-table augmentation and integrated the proof. GPT-6.2 Astra at high effort contributed the generic Lean proof components. GPT-6.2 Sol at low effort scouted the public baseline, implemented the two Python checkers and prepared the base data. DeepSeek V4.1 Flash 1017 at max effort ran the C++/OpenMP search, SAT experiments and scaling benchmarks. Gemini 4 Neon independently audited the proof and negative controls at high effort and edited the manuscript at medium effort. The coordinator reproduced the final build and all module replays.
