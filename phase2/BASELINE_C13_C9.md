# Stage 3.1 baselines for the thirteen- and nine-cycles

Public sources checked on 2026-11-27. These are the strongest explicit public lower constructions located in the dated search of papers, author repositories and releases, and the optimizationproblems tracker and submissions. The comparison uses the exact roots, including across different dimensions.

| Cycle | Reference | Strong-power dimension | Exact cardinality | Strict lower endpoint at 18 decimal places |
| --- | --- | ---: | --- | ---: |
| C13 | Emirhan Inan, 25 November 2026 | 522 | [418-digit integer](baseline/stage3/c13.json) | 6.302930359067765770 |
| C9 | Baumert et al., classical cube | 3 | [81](baseline/stage3/c9.json) | 4.326748710922225146 |
| C9 | Andrey Borovikov, 24 November 2026, equal-rate witness | 6 | [6561](baseline/stage3/c9-borovikov.json) | 4.326748710922225146 |

For an independent set of size M in the d-th strong power, the lower bound is M^(1/d). A new candidate of size K in dimension k strictly improves the baseline exactly when K^d > M^k.

## C13 sources and verification

| Construction | d | Root floor at 15 decimal places |
| --- | ---: | ---: |
| Itty, Rosin, Carstensen and Reichman, arXiv:2607.21517v2, M = 62530 | 6 | 6.300109117130195 |
| BPZ August Lean update | 522 | 6.302926729310108 |
| Protti v0.5.0, C13 **R8** | 522 | 6.302927046770772 |
| Griffin Long, GL2026, release v1.1 | 522 | 6.302927071589786 |
| Jingzhe Shi structural release | 522 | 6.302927403571109 |
| Inan | 522 | 6.302930359067765 |

The exact counts and immutable primary source links for the earlier rows are in [c13-history.json](baseline/stage3/c13-history.json). The first row is from the Itty et al. paper and explicit word list. The same paper's dimension 10 construction is for C7. Protti's C13 certificate is R8 in dimension 522. Protti's R10 in dimension 213 is for C11. The tracker page 9a is about C7 and provides related C13 references. Its GL2026 entry is backed by Long's pinned Lean source. Inan's tracker PR #398 was open when checked, and the author repository's default commit still matched the pinned deposit source. [Itty et al. v2](https://arxiv.org/abs/2607.21517v2) · [Protti v0.5.0](https://github.com/matthewprotti/c11-shannon-capacity-lower-bound/releases/tag/v0.5.0) · [Tracker 9a](https://teorth.github.io/optimizationproblems/constants/9a.html) · [Long PR #228](https://github.com/teorth/optimizationproblems/pull/228) · [Inan PR #398](https://github.com/teorth/optimizationproblems/pull/398)

Stage 3.1 checked the exact count ordering and the integer bracket for Inan's root. The staged Inan, Long, Protti and Shi source snapshots matched both the discovery checksums and the bytes served by their pinned public sources. The exact bracket establishes the rate of the stated count. For construction evidence, the earlier pinned Inan replays separately checked the finite base realization and recovered the 418-digit count by propagating the construction. The primary verifier also checked admissibility of the parsed substitution and terminal tables and reproduced the BPZ and Long controls. Both upstream programs exited zero in the prior recorded run. The explicit Itty word file was checked here for size, dimension, and independence by testing every potentially confusable neighbor by set membership. [Inan pinned implementation](https://github.com/emirhaninan/shannon-capacity-c7/tree/a710d89afaf32cf1dd85c3b0c7cff556f1f49afb) · [Prior construction replay](baseline/stage3/inan-c13-replay.log) · [Pinned Itty witness](https://github.com/nathanielitty/lower-bounds-for-shannon-capacity/blob/fe8966079013abaac21d1c08441500100f8e3b86/c13/CC_6_13_62530.txt)

The selected C13 construction has a successful prior finite replay. The earlier Protti, Long and Shi rows use source statements and exact counts, with no fresh Lean build for this stage. Their counts serve as historical comparisons.

## C9 sources and verification

The 81-word cube can be written as x + 2y + 4z = 0 modulo 9. A nonzero confusable difference would have each coordinate in {−1, 0, 1}. The largest nonzero signed term dominates the smaller ones, and the sum has magnitude at most 7, so the congruence excludes such a difference. Borovikov's coupled dimension-six construction has 6561 words and gives the exact same rate since 6561 = 81². The local replay enumerates both codes and checks their actual graph independence. Borovikov's conjecture about the exact Shannon capacity is separate from his constructive lower bound. The public search found no strictly better C9 construction. [Baumert et al.](https://math.mit.edu/~rstan/pubs/pubfiles/17.pdf) · [de Boer–Buys–Zuiddam formalization](https://github.com/jzuiddam/asymptotic-spectrum-distance) · [Borovikov deposit](https://zenodo.org/records/24484885) · [Author TeX](https://zenodo.org/records/24484885/files/odd-cycle-capacity-conjecture.tex)

## Exact reproduction

From the directory containing this document, with Python assertions enabled:

```sh
set -eu
python3 -B baseline/stage3/check_baselines.py
```

The bundled baseline checker verifies the JSON digests, integer brackets, exact ordering, and both explicit C9 witnesses. To reproduce the Itty geometry audit with its pinned data:

```sh
set -eu
itty_scratch=$(mktemp -d)
curl -fLsS https://raw.githubusercontent.com/nathanielitty/lower-bounds-for-shannon-capacity/fe8966079013abaac21d1c08441500100f8e3b86/c13/CC_6_13_62530.txt -o "$itty_scratch/CC_6_13_62530.txt"
python3 -B baseline/stage3/check_baselines.py --itty-words "$itty_scratch/CC_6_13_62530.txt"
```

To reproduce the prior Inan construction checks, use a Python 3 environment with NumPy and run the pinned source below. The commands use finite certificate data and do not require a Lean build.

```sh
set -eu
inan_scratch=$(mktemp -d)
git clone https://github.com/emirhaninan/shannon-capacity-c7.git "$inan_scratch/inan"
git -C "$inan_scratch/inan" checkout --detach a710d89afaf32cf1dd85c3b0c7cff556f1f49afb
(
  cd "$inan_scratch/inan"
  python3 -B c13/verify.py
  python3 -B independent_check/check_c13.py
)
```

For a strict C13 improvement, use `c13.json` as the external baseline and pass its digest from [SHA256SUMS](baseline/stage3/SHA256SUMS) with `--baseline-sha256`. For the C9 tie, use both structural checkers to recover the count and check the exact cross-power equality against `c9.json`. The strict-improvement CLI rejects equal roots. [C9 replay commands](PROOF.md#c9-replay)
