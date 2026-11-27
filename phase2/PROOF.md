# Proof and verification of the odd-cycle lower bounds

## Exact statements

Let \(C_n\) be the cycle on residues modulo \(n\), with edges at difference \(\pm1\). Two distinct words in its \(d\)-th strong power are nonadjacent exactly when some coordinate difference lies outside \(\{0,1,-1\}\). An independent set of size \(M\) proves \(\Theta(C_n)\ge M^{1/d}\).

The exact C11 counts are as follows.

**\(B_0\), v1.0.0 incumbent, dimension 213**

```text
15582599747725938556497387007339123693403494682504054348610751383542277727755627434157080590458611172608390494998068584563458916101473230372692587835786446
```

**\(M_1\), Stage 1, dimension 213**

```text
15591134491914401709869627317363574863375117262632984554863890710020185846438482471860434345982004244032787459255535682971554522191789261830834357860345096
```

**\(M_2\), Stage 2, dimension 213**

```text
15591194246977457486822150367534232276123952047749162389551550971606709971094077052406055780121893311214858780147418242315382686838337835603453486452667408
```

The exact C13 counts are as follows.

**\(B_{13}\), Inan incumbent, dimension 522**

```text
2297150827901959747139737451826412463524068876698866345968814378165616372386541116569482134904483532160166310139786473300562482906233610661186344482083181715926128195302986018093669945573578370198333525156793471991846130810121278039943684670087094139774504143850236629521169157440185926597427016670256552538902104396059442996340329661880492647484126073749332084600539451180631385261451705570295317582017651093392064512
```

**\(M_{13}\), Stage 3, dimension 522**

```text
2297333383004647530881604587489162458600709285437080518240723249419835120908261789711339323202753571237913356054728017521926704476423073098722693727945950681544374526464004088698004199854080167495523231884420178286511454217609784437168333776189780752396884476925673758438959101904070209126090700828221485543477360075809511227717230113319727810593374325536510626223325030077170178699870699565395509916121002917612224512
```

The C9 transfer produces the exact count \(M_9=81^{87}\) in dimension 261.

```text
10919346372035774928116086769780299722615977123221802683322521139493129790900880802771006432817387027981216471703864763045979382585181982025922478299353752591586189361
```

For each strict gain, the following table gives the exact radical gain, the exact rational \(p/q\) lying strictly between the two roots, and the difference between that rational and the prior displayed lower endpoint.

| Result | Exact radical gain | Approximate radical gain | Interior rational \(p/q\) | Exact difference of rational endpoints |
| --- | --- | ---: | ---: | ---: |
| C11 Stage 1 | \(M_1^{1/213}-B_0^{1/213}\) | \(1.36132477618\times10^{-5}\) | \(5295539648669765/10^{15}\) | \(13613247762/10^{15}\) |
| C11 Stage 2 | \(M_2^{1/213}-M_1^{1/213}\) | \(9.52854925804\times10^{-8}\) | \(5295539743955258/10^{15}\) | \(95285493/10^{15}\) |
| C13 Stage 3 | \(M_{13}^{1/522}-B_{13}^{1/522}\) | \(9.59531524914\times10^{-7}\) | \(6302931318599290/10^{15}\) | \(959531524230/10^{18}\) |
| C9 Stage 3 | \(M_9^{1/261}-81^{1/3}=0\) | 0 | Equal roots | 0 |

The prior rational endpoints in the strict-gain rows are respectively 5.295526035422003, 5.295539648669765, and 6.302930359067765770. For reference count \(B\) in dimension \(e\) and candidate \(M\) in dimension \(d\), integer exponentiation gives \(Bq^e<p^e\) and \(p^d<Mq^d<(p+1)^d\) in all three rows. Thus \(p/q-B^{1/e}>0\) and \(p/q\) is the 15-place floor of the candidate root. For C9, \(M_9^{1/261}=81^{1/3}=6561^{1/6}\) exactly. [C11 release pin](verification/baseline-v1.0.0.json) · [Stage 1 comparison pin](stage2/incumbent.json) · [Inan comparison pin](stage3/c13/incumbent.json) · [C9 exact reference](baseline/stage3/c9.json)

## Independence and cardinality

A typed node stores a family of independent sets indexed by a finite alphabet and a symmetric irreflexive relation on labels. Related families are disjoint and every word in one family is nonconfusable with every word in the other. A generator \((a_1,\ldots,a_k)\) makes a rectangle by taking the Cartesian product of the corresponding child families. Its cardinality is \(\prod_j |F_j(a_j)|\). Two generators require separation when their output labels coincide or are related. A related pair of input labels in any coordinate witnesses disjointness and nonconfusability of the two rectangles. Within each rectangle, a pair of different words differs in a child block, where independence supplies a separating physical coordinate. Induction over the DAG therefore establishes the family invariant and allows cardinality sums over rectangles. Concatenation adds child dimensions. The single terminal row gives the independent set counted by \(M\). [C11 composition](stage1/project/Composition.lean) · [C13 composition](stage3/c13/project/Composition.lean)

**C11 Stage 1.** The v1.0.0 typed DAG has 30 internal nodes and one terminal. Reverse-mode derivatives of the terminal count rank edits by their exact child-product weight times the adjoint of the output row. The search groups words by up to two existing blockers. The optional SciPy MILP uses scaled, rounded objective coefficients and a one-second limit to propose a packing for selected pools. Pairwise compatibility and exact unrounded scores are checked before a proposal can replace the greedy packing. A full integer DAG replay requires strict improvement after each accepted edit. The winning branch contains 112 initial internal exchanges, 39 terminal exchanges, and 145 internal polish exchanges. The separate terminal-only and C++/OpenMP trials are outside that replay. [Stage 1 methods and timings](docs/stage1-method.md) · [Blocker search](architecture/blocker_mwis.py) · [Terminal search](architecture/terminal_exchange.py)

**C11 Stage 2.** Labels 58–61 are produced at exactly one node each, respectively n19, n15, n15 and n10. Their rows are empty at all other internal nodes and in the bases. At the producing node, generator-word comparisons certify each new separation edge. A terminal word needs that edge only when its other coordinates fail to separate it from a competitor. Pairs relabelled in the same pass had equal old symbols at the changed position, so their separation already lies in another coordinate. Successive passes use the updated tables and relation. The four passes relabel 8, 2, 11 and 6 terminal words, respectively, and preserve dimension 213. [Stage 2 methods](docs/stage2-method.md) · [Accepted edit transcript](measurements/stage2/stage2-context.jsonl)

The rejected preliminary R11 run missed a Cartesian blocker and is excluded. The corrected run examined 188 factor pairs within its scope and gave zero gain, with zero additions and removals in the independent audit. [R11 evidence index](measurements/stage2/README.md) · [Rejection transcript](measurements/stage2/stage2-r11-rejection.log) · [Corrected audit](measurements/stage2/stage2-r11-audit.log)

**C13 Stage 3.** Inan’s reclassification on Long’s schedule is converted to an 85-label, 53-node typed representation. The weighted search accepts 146 edits with strict full-count increases. The terminal checks add zero edits. The final terminal has 3,657 generator words, using 47 R1 and 40 Rf base occurrences of dimension six. The physical verifier inputs contain the actual six-coordinate IDs. A separate fibre audit reconstructs every row using the quotient map \((a,b,c,d,e,f)\mapsto(b-2a,d+2c,e,f-a)\) modulo 13. Each listed fibre has 169 IDs indexed by the free coordinates \((a,c)\). The 728 nonzero physical closed-neighbour offsets project to 482 distinct nonzero syndrome offsets. Thus distinct vertices in a fibre are nonconfusable, and forbidden differences test within-row pairs and required cross-row pairs of distinct fibres. Required cross-row comparisons also check equal syndromes. The emitted Lean data bind these fibres to their literal physical IDs. [C13 finite audit](audit/C13.md) · [Measured seed](measurements/stage3/c13/c13-tables.json) · [Accepted edits](measurements/stage3/c13/c13-mwis.jsonl) · [Physical binding source](stage3/c13/project/PhysicalBindings.lean)

**C9 Stage 3.** The near-port search used 72 distinct affine companion cubes and 422 profiles. Weighted exchanges brought the dimension-261 construction to the exact classical rate. The separate dimension-six experiment uses the square of the classical 81-word cube. A pair of cube words is a closed-neighbour blocker precisely when its two factors are blockers, so the square blocker sets factor as Cartesian products. The outside blocker cardinalities 3, 4, 9, 12 and 16 have frequencies 78,732, 26,244, 236,196, 157,464 and 26,244. The packing search examined all 104,976 observed keys of sizes three and four, visited 183,708 DFS nodes, and recorded zero improvements. The experiment covers the specified replacement search on this tensor seed. No capacity or independence-number upper bound follows. [Near-port evidence](measurements/stage3/c9/) · [Tensor evidence](measurements/stage3/c9/tensor-evidence.json) · [Tensor implementation](search/stage3/c9/c9_direct_product_search.py)

## Proof authority and measurements

The benchmark host used one AMD EPYC 7513 socket (32 physical cores, 64 logical CPUs), 98,804,584 KiB RAM, Ubuntu 24.04.4 LTS, Linux 7.0.0-42-generic, and Lean 4.36.0 release commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, with a shared 16-logical-CPU affinity. [Host specifications](measurements/stage1/specs.log)

Both C11 certificates and all 42 Lean sources per stage regenerate byte for byte. Both independent solver-free checkers verify actual finite separation and count, using bitsets with pair checks and tries with sparse polynomials, respectively. The proof authority replayed all 42 modules of each clean Lean 4.36.0 build. The literal statements are `exists_code`, `record_bound` in Stage 1, and `exists_code`, `comparison_bound` in Stage 2. [Stage 1 theorem](stage1/project/Main.lean) · [Stage 2 theorem](stage2/project/Main.lean)

| Stage | Build wall / user / system seconds | Build peak RSS KiB | Kernel replays | Replay wall / user / system seconds | Replay peak RSS KiB |
| --- | --- | ---: | ---: | --- | ---: |
| C11 Stage 1 | 56.62 / 120.85 / 21.63 | 3,644,068 | 42/42 | 257.99 / 65.77 / 193.05 | 3,319,884 |
| C11 Stage 2 | 57.70 / 123.69 / 21.68 | 3,649,900 | 42/42 | 258.32 / 66.85 / 192.49 | 3,324,156 |
| C13 Stage 3 | 254.50 / 659.74 / 57.96 | 9,073,552 | 94/94, three concurrent jobs | 243.18 / 270.96 / 455.91 | 6,717,480 |

GNU time measures each command separately. The replay aggregate sums the sequential elapsed and CPU times and takes the maximum of the individual peak RSS values. The initial Stage 1 harness tried to write its final marker using a relative path after changing directory. All 46 per-command timings record exit zero, and the distributed harness resolves the evidence path before changing directory. A separate Stage 2 exploratory Python factor-pair enumeration ran locally and timed out after 90 seconds. The run and any partial results were excluded from the reported search results and timings. [Stage 1 complete metrics TSV](measurements/stage1/proof/metrics.tsv) · [Stage 2 complete metrics TSV](measurements/stage2/proof/metrics.tsv) · [Replay harness](architecture/remote_verify.sh)

The C13 replay group ran with `KERNEL_JOBS=3` and exited 0. GNU time measured 243.18 seconds of group elapsed time. The 94 individual elapsed times sum to 724.19 seconds because jobs overlapped. Group user and system times come from the same GNU time record. The group maximum RSS is the value reported by GNU time and does not measure peak combined memory across the three simultaneous jobs. The C11 rows above sum sequential module times and take the maximum individual RSS. [C13 complete metrics TSV](measurements/stage3/c13/proof/metrics.tsv) · [Raw C13 group timing](measurements/stage3/c13/proof/kernel-group.time) · [Per-module logs and timings](measurements/stage3/c13/proof/)

The two C11 negative controls introduce a real adjacent pair while preserving the affected row's size, then increment only the declared cardinality by one. The controls fail at the independence and exact-count obligations, respectively. Restoration passes. Both stages record exits 1, 1 and 0 in this order. [Stage 1 negative evidence](measurements/stage1/negative/) · [Stage 2 negative evidence](measurements/stage2/negative/)

C11 authority axiom outputs, verbatim:

```text
'OddCycle.Certificate.exists_code' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddCycle.Certificate.independence' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddCycle.Certificate.record_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```text
'OddCycle.Certificate.exists_code' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddCycle.Certificate.independence' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddCycle.Certificate.comparison_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The C11 emitted project sources have zero occurrences of `sorry`, `admit`, `native_decide`, or project-local `axiom` and `constant` declarations. The axiom transcripts confirm the dependencies of the audited theorems. [Stage 1 raw axiom output](measurements/stage1/proof/axioms.log) · [Stage 2 raw axiom output](measurements/stage2/proof/axioms.log)

**C13 authority status.** Both independent physical Python verifiers passed and recovered exactly \(M_{13}\). Their elapsed times were 6.10 and 20.58 seconds, with peak RSS of 58,236 and 98,764 KiB respectively. The static audit checked the 94-module inventory and decoded the emitted data. The emitted sources have zero occurrences of the forbidden constructs listed above. After raising the recursion and exponentiation thresholds, C13 Main passed in isolation and the authoritative full clean Lean build exited 0. The clean build took **254.50 s wall, 659.74 s user and 57.96 s system**, with **9,073,552 KiB peak RSS**. All 94 kernel replays passed. [Clean build transcript](measurements/stage3/c13/proof/build.log) · [Clean build timing](measurements/stage3/c13/proof/build.time) · [Physical bitset transcript](measurements/stage3/c13/c13-verify.log) · [Physical trie transcript](measurements/stage3/c13/c13-auditverify.log) · [Static audit](audit/C13.md)

The C13 occupied-fibre mutation introduced a physical adjacency and failed the base independence obligation. The separate \(M+1\) mutation failed the terminal count obligation. The restored build exited 0, the independent projection check recovered the exact \(M_{13}\), and the canonical project snapshots matched.

| C13 negative control | Wall seconds | User seconds | System seconds | Peak RSS KiB | Exit |
| --- | ---: | ---: | ---: | ---: | ---: |
| Occupied-fibre adjacency | 108.26 | 221.29 | 9.05 | 7,873,032 | 1 |
| Claimed cardinality plus one | 178.95 | 361.63 | 15.89 | 9,075,204 | 1 |
| Restored project | 26.38 | 53.75 | 3.99 | 3,018,044 | 0 |

[Negative-control metrics TSV](measurements/stage3/c13/negative/metrics.tsv) · [Control summary](measurements/stage3/c13/negative/summary.json) · [Restored projection check](measurements/stage3/c13/negative/03-restored.projected.json) · [Raw control evidence](measurements/stage3/c13/negative/)

C13 authority axiom output, verbatim. [Raw axiom transcript](measurements/stage3/c13/proof/axioms.log)

```text
'OddCycle.Certificate.exists_code' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddCycle.Certificate.independence' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddCycle.Certificate.comparison_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddCycle.Certificate.integer_comparison' depends on axioms: [propext]
'OddCycle.Certificate.root_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddCycle.Certificate.Base0.baseBlock' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddCycle.Certificate.Base0.block_membership' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddCycle.Certificate.Base1.baseBlock' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddCycle.Certificate.Base1.block_membership' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Reproduction

Commands use paths relative to this file. Use Python 3.11 or later. The Lean projects pin Lean 4.36.0 and the dependency revisions in their Lake manifests. Use Bash for the Lean loops and Linux with GNU time for the timed negative controls. Installing the pinned Lake dependencies or fetching the C9 source requires network access.

### Exact certificate replay

The combined command replays and independently verifies all three certificates, compares the JSON bytes, and checks the regenerated Lean module inventories and bytes against the supplied projects. Omit `--c13` for the C11-only replay.

```sh
set -eu
python3 -B reproduce.py --lean-sources --c13
python3 -B baseline/stage3/check_baselines.py
```

The final combined replay reproduced all three certificate JSON files and all 42 + 42 + 94 Lean modules byte for byte in 47.29 seconds wall time. [Regeneration transcript](measurements/regeneration-final.log) · [GNU time record](measurements/regeneration-final.time)

To replay C13 separately, restore the measured Inan seed’s physical rows, replay the accepted edits, and finalize the result. The certificate comparison is byte for byte.

```sh
set -eu
c13_tmp=$(mktemp -d)
c13_pin=210af2b9df5cd2e5f2cf54d05dfa7b37770e6da60e8eab9e62ee289a484ea316
python3 -B architecture/transfer/syndrome_tables.py restore \
  measurements/stage3/c13/c13-tables.json "$c13_tmp/seed.json"
python3 -B architecture/replay_edits.py "$c13_tmp/seed.json" "$c13_tmp/draft.json" \
  measurements/stage3/c13/c13-mwis.jsonl
python3 -B verification/finalize_candidate.py "$c13_tmp/draft.json" \
  "$c13_tmp/candidate.json" --baseline stage3/c13/incumbent.json --baseline-sha256 "$c13_pin"
cmp "$c13_tmp/candidate.json" stage3/c13/candidate.json
for checker in verify.py audit_verify.py; do
  python3 -I -B "verification/$checker" "$c13_tmp/candidate.json" \
    --baseline stage3/c13/incumbent.json --baseline-sha256 "$c13_pin"
done
```

Generate the staged C13 Lean sources and compare the manifest. The optimized revision checks the sparse coordinate first and preserves the finite checks and statements.

```sh
set -eu
c13_lean_tmp=$(mktemp -d)
python3 -B formal/c13_emit/generate.py --certificate stage3/c13/candidate.json \
  --predecessor baseline/release-v1.0.0 --base-revision optimized \
  --out "$c13_lean_tmp/project"
cmp "$c13_lean_tmp/project/sources.sha256" stage3/c13/project/sources.sha256
```

### C9 replay

Both structural checkers recover the exact C9 count. Compare its root with the pinned reference by cross-power equality. The strict-improvement CLI rejects a tie.

```sh
set -eu
c9_tmp=$(mktemp -d)
python3 -m venv "$c9_tmp/venv"
"$c9_tmp/venv/bin/python" -m pip install numpy
mkdir "$c9_tmp/inan"
curl -fLsS \
  https://codeload.github.com/emirhaninan/shannon-capacity-c7/tar.gz/a710d89afaf32cf1dd85c3b0c7cff556f1f49afb \
  -o "$c9_tmp/inan.tar.gz"
tar -xzf "$c9_tmp/inan.tar.gz" -C "$c9_tmp/inan" --strip-components=1
"$c9_tmp/venv/bin/python" -B architecture/transfer/c9_ports.py \
  "$c9_tmp/inan/c13/verify.py" "$c9_tmp/seed.json"
python3 -B architecture/replay_edits.py "$c9_tmp/seed.json" "$c9_tmp/tie.json" \
  measurements/stage3/c9/c9-mwis.jsonl measurements/stage3/c9/c9-terminal.jsonl \
  measurements/stage3/c9/c9-polish.jsonl
PYTHONPATH=verification python3 -B - "$c9_tmp/tie.json" <<'PY'
import json
from pathlib import Path
import sys
from verify import verify_structure
from audit_verify import audit_structure

data = json.loads(Path(sys.argv[1]).read_bytes())
n, d, M = verify_structure(data)
assert (n, d, M) == audit_structure(data) == (9, 261, 81**87)
reference = json.loads(Path("baseline/stage3/c9.json").read_bytes())
assert n == reference["n"] and M ** reference["d"] == int(reference["M"]) ** d
PY
python3 -B search/stage3/c9/c9_direct_product_search.py \
  --out-dir "$c9_tmp/tensor" --max-inserts 8 --max-jobs 110000 \
  --pool-cap 96 --dfs-budget 30000 --materialized-checks 16
```

### Lean and negative controls

Copy each project into a separate fresh build directory or use a clean checkout of each supplied project. From this document's directory, the following runs the projects' builds, every module in each recorded inventory, and the axiom reports. Run the block for each stage by selecting the corresponding value of `stage`.

```bash
set -euo pipefail
stage=stage1  # Use stage2 for the second C11 project.
(
  cd "$stage/project"
  sha256sum -c sources.sha256
  lake exe cache get
  lake build
  while IFS= read -r entry; do
    module=${entry#./}
    module=${module%.lean}
    lake env leanchecker --verbose "${module//\//.}"
  done < "../../measurements/$stage/proof/modules.txt"
  lake env lean Main.lean
)
```

The timed negative-control runners require a populated project build under `/root/shannon_phase2` and an active pane in the `shannon_phase2` tmux session. From that pane, use a fresh evidence directory under the workspace, outside the project. The `--plan` option checks mutation witnesses without launching a build.

```bash
set -euo pipefail
cd /root/shannon_phase2
stage=stage1  # Use stage2 for the second C11 project.
neg_tmp=$(mktemp -d "$PWD/c11-negative.XXXXXX")
python3 -B audit/negative_replay.py "$stage/project" \
  --certificate certificates/c11.json --evidence "$neg_tmp/negative"
```

For the C13 project, the supplied `modules.txt` lists all 94 local modules in dependency order. Its negative runner uses an occupied-fibre substitution as the adjacency witness and separately increments the claimed count by one. These commands reproduce the intended checks. [C13 emitter and replay instructions](formal/c13_emit/README.md) · [C13 control details](audit/C13.md)

```bash
set -euo pipefail
(
  cd stage3/c13/project
  sha256sum -c sources.sha256
  lake exe cache get
  lake build Main
  while IFS= read -r module; do
    lake env leanchecker --verbose "$module"
  done < modules.txt
  lake env lean Main.lean
)
```

Run the C13 controls from the same remote workspace and tmux session after the authoritative build populates the project cache.

```bash
set -euo pipefail
cd /root/shannon_phase2
c13_neg_tmp=$(mktemp -d "$PWD/c13-negative.XXXXXX")
python3 -B audit/c13_project.py stage3/c13/project \
  --certificate-sha256 129dccbb210c388c7e316980fe6afaf89a0e0e020d128a14c764ac3531074568 \
  --baseline-sha256 210af2b9df5cd2e5f2cf54d05dfa7b37770e6da60e8eab9e62ee289a484ea316 \
  --evidence "$c13_neg_tmp/negative"
```

## Attribution and limitations

The layered composition framework and the C13 port construction are due to Pjotr Buys, Sven Polak and Jeroen Zuiddam. C11 starts from the [v1.0.0 extension](https://github.com/Hallllllll/c11-shannon-capacity-lean4/releases/tag/v1.0.0) of Matthew Protti's R10 in the [v0.5.0 release](https://github.com/matthewprotti/c11-shannon-capacity-lower-bound/releases/tag/v0.5.0). C13 starts from Emirhan Inan's avoidance reclassification on Griffin Long’s schedule. The C13 project NOTICE identifies that construction lineage separately from the C11 v1.0.0 source used for shared Lean infrastructure. The C9 comparison traces the classical cube to Baumert, McEliece, Rodemich, Rumsey, Stanley and Taylor and includes Andrey Borovikov's equal-rate witness. [BPZ formalization](https://github.com/spectra-research/shannon-capacity-lean) · [Long artifact](https://github.com/griffinwork40/shannon-capacity-c15-c19) · [Inan’s pinned code](https://github.com/emirhaninan/shannon-capacity-c7/tree/a710d89afaf32cf1dd85c3b0c7cff556f1f49afb) · [C13 project NOTICE](stage3/c13/project/NOTICE) · [C9 sources](BASELINE_C13_C9.md)

AI assistance included GPT-6.2 Astra at ultra effort for coordination and construction design, Astra at high effort for proof generation, and GPT-6.2 Sol at low and medium effort for baseline work, independent verification and audit. A separate bounded-search worker was explicitly routed to DeepSeek V4.1 Flash 1017 at max effort. The worker could not independently attest the serving backend. The finite evidence consists of the retained certificates, exact checks, proof sources and transcripts.

All claims concern explicit lower constructions. Search limits, greedy completions, and rounded MILP proposals establish no local or global optimality. A failed or zero-gain search is evidence within its recorded scope. The reported timings and negative controls belong to their respective pinned projects and measured runs.
