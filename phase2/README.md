# Explicit Shannon capacity lower bounds for odd cycles

This study improves explicit independent-set constructions for the eleven- and thirteen-cycles. The result for the nine-cycle ties the classical lower bound. A code of size \(M\) in the \(d\)-th strong power of \(C_n\) gives \(\Theta(C_n)\ge M^{1/d}\). The decimal bounds in the table are exact rationals.

| Construction | Dimension | Labels | Certified lower endpoint | Exact comparison | Evidence |
| --- | ---: | ---: | ---: | --- | --- |
| C11 Stage 1 (v2.0.0 candidate) | 213 | 58 | 5.295539648669765 | Strict gain over C11 v1.0.0 | [Lean project](stage1/project/) · [Certificate](stage1/candidate.json) |
| C11 Stage 2 | 213 | 62 | **5.295539743955258** | Strict gain over Stage 1 | [Lean project](stage2/project/) · [Certificate](stage2/candidate.json) |
| C13 Stage 3 | 522 | 85 | **6.302931318599290** | Strict gain over Inan | [Lean proof and replay](measurements/stage3/c13/proof/) · [Negative controls](measurements/stage3/c13/negative/summary.json) · [Certificate](stage3/c13/candidate.json) |
| C9 Stage 3 | 261 | 7 | 4.326748710922225 | Exact tie, \((81^{87})^{1/261}=81^{1/3}\) | [Near-port logs](measurements/stage3/c9/) · [Tensor evidence](measurements/stage3/c9/tensor-evidence.json) |

Both C11 projects passed a clean Lean 4.36.0 build, 42 separate kernel replays, and two negative controls with a successful restored build. C13 passed both independent solver-free physical verifiers, the authoritative clean Lean build, and all 94 per-module kernel replays in a three-job group. Both C13 negative controls rejected the intended mutations, and the restored build and projected count check passed. The C11 replay totals are sums from sequential runs. The C9 experiments establish the stated tie and record results within the tested search scopes. [Proof, exact counts and reproduction](PROOF.md)

## Reproduce the results

Run from the directory containing this README. Use Python 3.11 or later. The combined command replays the accepted edits for both C11 stages and C13, runs both independent checkers, and compares all three certificates and their regenerated Lean sources byte for byte. Omit `--c13` to replay only the two C11 stages.

```sh
set -eu
python3 -B reproduce.py --lean-sources --c13
python3 -B baseline/stage3/check_baselines.py
```

The final combined replay reproduced all three certificate JSON files and all 42 + 42 + 94 Lean modules byte for byte in 47.29 seconds wall time. [Regeneration transcript](measurements/regeneration-final.log) · [GNU time record](measurements/regeneration-final.time)

To check the physical C13 certificate against the pinned Inan benchmark:

```sh
set -eu
c13_pin=210af2b9df5cd2e5f2cf54d05dfa7b37770e6da60e8eab9e62ee289a484ea316
for checker in verify.py audit_verify.py; do
  python3 -I -B "verification/$checker" stage3/c13/candidate.json \
    --baseline stage3/c13/incumbent.json --baseline-sha256 "$c13_pin"
done
```

The proof gives commands for C13 edit replay, C9 search replay, Lean builds, module checks, and negative controls. [Reproduction details](PROOF.md#reproduction)

## Methods and evidence

C11 Stage 1 used a bounded weighted blocker search over the typed substitution DAG. Stage 2 introduced four context-specific labels. C13 translated Inan's reclassified seed into typed tables and accepted 146 weighted edits. The rounded MILP objective proposed some internal packings for consideration. Exact integer rescoring, graph-separation checks, and full count replay establish the reported results. [Stage 1 methods](docs/stage1-method.md) · [Stage 2 methods](docs/stage2-method.md) · [C13 finite audit](audit/C13.md)

- **C11 Stage 1.** [Complete metrics TSV](measurements/stage1/proof/metrics.tsv) · [Raw axiom output](measurements/stage1/proof/axioms.log) · [Negative controls](measurements/stage1/negative/)
- **C11 Stage 2.** [Complete metrics TSV](measurements/stage2/proof/metrics.tsv) · [Raw axiom output](measurements/stage2/proof/axioms.log) · [Negative controls](measurements/stage2/negative/)
- **C13 Stage 3.** [Complete metrics TSV](measurements/stage3/c13/proof/metrics.tsv) · [Raw kernel group timing](measurements/stage3/c13/proof/kernel-group.time) · [Negative-control metrics TSV](measurements/stage3/c13/negative/metrics.tsv) · [Restoration summary](measurements/stage3/c13/negative/summary.json) · [Clean build timing](measurements/stage3/c13/proof/build.time) · [Raw axiom output](measurements/stage3/c13/proof/axioms.log) · [Bitset verifier transcript](measurements/stage3/c13/c13-verify.log) · [Trie verifier transcript](measurements/stage3/c13/c13-auditverify.log) · [Public baseline comparison](BASELINE_C13_C9.md)
- **C9 Stage 3.** [Exact tensor evidence](measurements/stage3/c9/tensor-evidence.json) · [Near-port search logs](measurements/stage3/c9/)

The construction uses the composition framework of Pjotr Buys, Sven Polak and Jeroen Zuiddam. The C11 lineage runs through Matthew Protti's R10 and the C11 v1.0.0 extension. The C13 lineage runs through BPZ, Griffin Long and Emirhan Inan. The work was AI-assisted. The proof gives attribution, the division of model work, and the limits of the evidence. [Attribution and limitations](PROOF.md#attribution-and-limitations) · [C13 project NOTICE](stage3/c13/project/NOTICE)
