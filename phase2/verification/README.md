# Typed certificate verification

Run with Python 3.10 or later from this directory.

```sh
python3 -B finalize_candidate.py draft.json candidate.json --digits 15
python3 -B verify.py candidate.json
python3 -B audit_verify.py candidate.json
```

The default reference is the dimension-213 v1.0.0 certificate. Each checker embeds the SHA-256 of `baseline-v1.0.0.json`. To compare against a different trusted previous-stage record, give all three commands `--baseline previous.json --baseline-sha256 DIGEST`. Obtain the digest from the trusted stage handoff. The reference file has `n`, `d` and `M` fields and may include provenance. Candidate-embedded incumbent fields have no bearing on the comparison.

Certificates retain the v1 typed DAG fields `base_dimension`, `sep`, `bases`, `tables`, `nodes` and `root`. Supply cycle size `n` (at least 3), claimed dimension `d`, exact count `M` and rational `L: {"num": "...", "den": "..."}`. The legacy `dimension` and `Lnum`/`Lden` fields are accepted. An integer `L`, when paired with `Lnum` and `Lden`, declares alphabet size. Otherwise the alphabet size comes from `sep`, with no fixed label limit. The finalizer can accept a draft with the rational omitted, and emits canonical fields to a new file. Scalar integers can be decimal strings. Label IDs and encoded base vertex IDs are JSON integers.

Base vertex IDs encode base-`n` coordinates least significant first. The separation matrix must be symmetric and irreflexive. Tables contain one row per output label, with a single output row at the terminal. The DAG nodes are listed in topological order. The two checkers independently verify separation and reconstruct the root dimension and count using coordinate bitsets and pairwise checks in one implementation, and tries and sparse polynomials in the other.

For candidate dimension `d`, reference dimension `e`, counts `M` and `B`, and rational `p/q`, both require `M^e > B^d` and `B*q^e < p^e`, with `p^d <= M*q^d`. The finalizer verifies the two adjacent integer powers that bracket the scaled root. It increases precision if the requested decimal floor is too coarse to establish a strict improvement.
