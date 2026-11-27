# Phase 2 Stage 1.1 — C11 baseline

The Phase 2 incumbent is the v1.0.0 construction in the 213rd strong power of the eleven-cycle. Its independent-set cardinality is exactly

```text
15582599747725938556497387007339123693403494682504054348610751383542277727755627434157080590458611172608390494998068584563458916101473230372692587835786446
```

For this cardinality M, the release proves Θ(C₁₁) ≥ M^(1/213) > **5295526035422003/1000000000000000** (5.295526035422003). The constructed root has decimal floor 5.29552603542200373184948720 at 26 places. A strict improvement by a candidate in dimension 213 requires a verified cardinality greater than M.

Protti's original R10 code in dimension 213 has exact cardinality

```text
15582586090557143524934051605443136904729933830494234387625652511238161574916839372123149750083049477381054551299577047578167518160385837117810087560279395
```

Its published rational lower bound is 5295526013632343/1000000000000000. With a = 5295526035422003 and b = 1000000000000000, a direct integer check confirmed M_R10 × b^213 < a^213 < M × b^213 < (a + 1)^213. The 26-place floor was also checked with integer powers. [Protti v0.5.0](https://github.com/matthewprotti/c11-shannon-capacity-lower-bound/releases/tag/v0.5.0)

## Source and verification

The local clone contained the official release commit `3326aab9a574d33f59ddbee9aefc8f88f1f538ff`. The public v1.0.0 release points to this commit. The source files were exported directly from its Git tree into [release-v1.0.0](release-v1.0.0/), with the Lean proof and dependency pins, generated tables and schedule, JSON certificate, two Python checkers, and pinned Protti inputs and attribution. [Official v1.0.0 release](https://github.com/Hallllllll/c11-shannon-capacity-lean4/releases/tag/v1.0.0)

- [Main.lean](release-v1.0.0/Main.lean) states the existence and capacity theorems. [Schedule.lean](release-v1.0.0/Schedule.lean) defines M and checks its terminal weighted count. [PROOF.md](release-v1.0.0/PROOF.md) documents the construction and ablations.
- [certificates/c11.json](release-v1.0.0/certificates/c11.json) hashes to `25a66e4ceb5584fa8a6bbde585213fe0e94c6b384e8a042798d639288fd808a2`. Both bundled Python checkers passed and independently returned dimension 213 and the exact M above. All pinned Protti input hashes matched. [Import checksums](SHA256SUMS)
- The release records the Lean 4.36.0 build and per-module kernel replay. Its axiom output for the three audited theorems lists `propext`, `Classical.choice` and `Quot.sound`. Stage 1.1 used the recorded Lean evidence and reran the lightweight Python checks. [Tagged axiom output](release-v1.0.0/measurements/final/axioms.log)

## Public comparison checked 2026-11-27

Issue #4 is the v1.0.0 authors' report of the R10 extension. It describes 10 additions at node 10, 7 at node 30, and 262 additional terminal words, with the two internal edits accounting for about 96.8% of the cardinality gain when paired with the original terminal. The public issue page and GitHub comments endpoint showed zero comments at the time of review. [Protti issue #4](https://github.com/matthewprotti/c11-shannon-capacity-lower-bound/issues/4)

Protti's latest release and repository landing page still list R10 as his strongest released C11 construction. The v1.0.0 extension was the strongest public C11 construction found in this check. [Protti repository](https://github.com/matthewprotti/c11-shannon-capacity-lower-bound) · [v1.0.0 release](https://github.com/Hallllllll/c11-shannon-capacity-lean4/releases/tag/v1.0.0)
