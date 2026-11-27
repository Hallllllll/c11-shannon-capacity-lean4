# Odd-cycle Shannon capacity, Phase 2

## Resume Snapshot

All three constructive records passed clean Lean builds, per-module kernel replay and negative controls. C11 reached 5295539743955258/10^15 at d=213 with 62 labels; C13 reached 6302931318599290/10^15 at d=522 with 85 labels. C9 tied its classical benchmark. Publication review is complete. The self-contained review package and the payloads of its ZIP passed exact credential and path scans. All checklist items are complete. No repository was pushed. Coordinator Astra ultra, Sol low verification, Sol medium audit, Astra high proof generator; DeepSeek V4.1 Flash 1017 explicitly routed at max (service identity not independently attested). Host AMD EPYC 7513, 32 physical/64 logical, one socket, 98804584 KiB RAM, Ubuntu 24.04.4 LTS kernel 7.0.0-42-generic, Lean 4.36.0 commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9.

## Stage 1 — C11 R10 weighted upgrade (v2.0.0 candidate)

- [x] **1.1** Sol low. Import the v1.0.0 tables and exact dimension-213 baseline. Checked public issue 4, zero comments. The 53 pinned files passed checksums; both Python checkers reproduced d=213, 58 labels, M=15582599747725938556497387007339123693403494682504054348610751383542277727755627434157080590458611172608390494998068584563458916101473230372692587835786446, L=5295526035422003/10^15. Source commit 3326aab9a574d33f59ddbee9aefc8f88f1f538ff.
- [x] **1.2** DeepSeek V4.1 Flash 1017 max and Astra. Jointly optimize all internal tables by terminal-weighted MWIS, 1-for-2 and 2-for-k exchanges, cell retyping and symmetry twists. All 30 internal tables were scored by adjoints of the full 31-node DAG. The integer-rescored MILP/greedy neighborhoods accepted 112 + 145 internal replacements over 48 rounds, including 1-for-2, 2-for-3, 2-for-4 and 2-for-5 changes. A global terminal pass supplied 39 further exchanges. The direct C++/OpenMP portfolio incl. retyping and sep-preserving swaps completed fixed work on 1/4/8/16 logical CPUs; its standalone gain was below the selected candidate. The base single-cell scan found zero positive-gradient moves with at most two blockers. The selected rational is 5295539648669765/10^15. Coord. Astra ultra and DeepSeek max. Detailed limited-neighborhood traces are in measurements/stage1/.
- [x] **1.3** Sol low, Astra high, Sol medium. Verify a strict gain with two independent checkers, clean Lean 4.36.0 build, per-module leanchecker, axioms and two negative controls, All passed. Exact M=15591134491914401709869627317363574863375117262632984554863890710020185846438482471860434345982004244032787459255535682971554522191789261830834357860345096, d=213, 58 labels, L=5295539648669765/10^15. The strict integer comparison is M₀ × 10^3195 < 5295539648669765^213 < M × 10^3195. The independent audit decoded all 31 Lean tables; 42 per-module kernel replays exited 0, including each changed proof. Exact ΔM = 8534744188463153372240310024451169971622580128930206253139326477908118682855037703353755523393071424396964257467098408095606090316031458141770024558650, exact root gain M₁^(1/213) − M₀^(1/213) ≈ 0.0000136132477618234222592. Timed controls (wall/user/system seconds, peak KiB, exit): adjacent 9.47/10.46/1.51, 3068348, 1; M+1 25.89/38.41/2.88, 3650776, 1; restored 10.48/19.04/2.00, 2785416, 0. See measured rows and verbatim axiom output below.

## Stage 2 — C11 extended recursion or expanded labels

- [x] **2.1** Astra and DeepSeek V4.1 Flash 1017 max. Searched expansion beyond 58 against the proven Stage 1 certificate. Singleton-only augmentation tried 204/41/43/206 supported rectangles over four root children without a free insertion. Context-specific retyping introduced labels 58–61 in n19,n15,n15,n10, relabelling 8,2,11,6 terminal entries. Exact d=213, 62 labels, candidate M=15591194246977457486822150367534232276123952047749162389551550971606709971094077052406055780121893311214858780147418242315382686838337835603453486452667408, L=5295539743955258/10^15, ΔM=59755063055776952523050170657412748834785116177834687660261586524124655594580545621434139889067182071320891882559343828164646548573772619128592322312. Two-sided integer threshold passed. Alternative R11 scope is reported separately. Astra ultra design/implementation; DeepSeek V4.1 Flash 1017 max routing requested for independent R11 search.
- [x] **2.2** Sol low, Astra high, Sol medium. Generated and fully checked the Stage 2 compositional proof. Independent table audit and both Python checks passed. Clean build, all 42 kernel replays and restored build exited 0. The two corrupted builds exited 1. Candidate and all 42 Lean sources reproduced byte-for-byte from the Stage 1 certificate and measured Stage 2 edits. Stage 2 root gain over Stage 1 is exactly the difference of their 213th roots, approximately 9.52854925804 × 10^-8. A rejected preliminary R11 result left seed blocker 2144849; after fixing the inclusion check, 188 examined factor pairs yielded no strict tensor-square gain. The stronger proved rate comes from the 62-label construction.

## Stage 3 — C13 then C9

- [x] **3.1** Sol low. Verify latest public C13 and C9 baselines in exact arithmetic, including Protti, arXiv:2607.21517 and GL2026. BASELINE_C13_C9.md complete, Sol low: Inan C13 d=522, M=2297150827901959747139737451826412463524068876698866345968814378165616372386541116569482134904483532160166310139786473300562482906233610661186344482083181715926128195302986018093669945573578370198333525156793471991846130810121278039943684670087094139774504143850236629521169157440185926597427016670256552538902104396059442996340329661880492647484126073749332084600539451180631385261451705570295317582017651093392064512, floor 6302930359067765770/10^18; freshly rechecked public verifier and relative ordering vs Long, structural and Protti. C9 d=3 M=81, root 81^(1/3), floor 4326748710922225146/10^18, Borovikov d=6 M=6561 gives equality of exactly the same radical. Both C9 witnesses passed finite checking.
- [x] **3.2** DeepSeek V4.1 Flash 1017 max and Astra. C13 first: converted exact Inan flags to 85 typed labels and 53 nodes at d=522. 146 accepted weighted edits, M=2297333383004647530881604587489162458600709285437080518240723249419835120908261789711339323202753571237913356054728017521926704476423073098722693727945950681544374526464004088698004199854080167495523231884420178286511454217609784437168333776189780752396884476925673758438959101904070209126090700828221485543477360075809511227717230113319727810593374325536510626223325030077170178699870699565395509916121002917612224512, rational 6302931318599290/10^15, ΔM=182555102687783741867135662749995076640408738214172271908871254218748521720673141857188298270039077747045914941544221364221570189462437536349245862768965618246331161018070604334254280501797297189706727626706294665323407488506397224649106102686612622380333075437128917789944463884282528663684157964933004575255679750068231376900451439235163109248251787178541622785578896538793438418993995100192334103351824220160000. Both independent exact geometry verifiers accepted. C9 next: 72 affine companion cubes, 422 profiles, 261D seven-family schedule, weighted MWIS and contextual refinements. Best M=81^87=10919346372035774928116086769780299722615977123221802683322521139493129790900880802771006432817387027981216471703864763045979382585181982025922478299353752591586189361, d=261, exactly the classical rate; zero gain. In the 6D tensor outside candidates require at least 3 blockers; all 104976 observed 3-/4-blocker keys checked (183708 DFS nodes), no improvements. The test makes no global optimality assertion.
- [x] **3.3** Sol low, Astra high, Sol medium. Certify every strict record with both checkers, remote clean build, individual Lean kernel replays, axiom output and two negative tests. All passed for C13. All 94 checked modules, two solver-free physical verifier passes and 1/1/0 controls are recorded below. C9 tied its incumbent.
- [x] **3.4** Sol low and Astra medium. Finalized README.md, PROOF.md, the audit, and the benchmark table. The final reviewer confirmed all five pre-publication findings resolved and independently matched the raw metrics. The three certificates and 42 + 42 + 94 Lean modules regenerated byte-for-byte in 47.29 seconds. All 51 / 51 / 106 canonical project files match the independently recorded source snapshots. The review export contains 960 files including this notebook. Its fixed-string, exact-secret and token scans returned zero findings, including the archive payloads. Local document targets resolve. No public tag or GitHub push.

### Stage 1 authoritative evidence


{'Operation': 'build', 'Wall seconds': '56.62', 'User seconds': '120.85', 'System seconds': '21.63', 'Peak RSS KiB': '3644068', 'Exit': '0'}
{'Operation': 'all 42 sequential replays', 'Wall seconds': '257.99', 'User seconds': '65.77', 'System seconds': '193.05', 'Peak RSS KiB': '3319884', 'Exit': '0'}


```text
'OddCycle.Certificate.exists_code' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddCycle.Certificate.independence' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddCycle.Certificate.record_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

All 46 timed commands exited 0. The first harness used a relative path in its final status-marker write after changing directories; the per-command GNU time records above establish all exits independently. The marker path is corrected in the distributed runner.

Stage 2 execution deviation: the search worker launched a local exploratory Python factor-pair enumeration, which timed out after 90 seconds. It was stopped and its results are excluded. All retained Stage 2 results are sourced from the dedicated remote tmux measurements. The separate Stage 1 search worker was routed with the explicit DeepSeek max override but reported that it could not independently attest its backend identity.

### Stage 2 authoritative evidence

{'Operation': 'build', 'Wall seconds': '57.70', 'User seconds': '123.69', 'System seconds': '21.68', 'Peak RSS KiB': '3649900', 'Exit': '0'}
{'Operation': 'all 42 sequential replays', 'Wall seconds': '258.32', 'User seconds': '66.85', 'System seconds': '192.49', 'Peak RSS KiB': '3324156', 'Exit': '0'}

```text
'OddCycle.Certificate.exists_code' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddCycle.Certificate.independence' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddCycle.Certificate.comparison_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Negative controls (wall/user/system seconds, peak KiB, exit):
- 01-adjacent: 9.72, 10.78, 1.40, 3098976, 1
- 02-m-plus-one: 26.16, 39.94, 2.60, 3648048, 1
- 03-restored: 11.15, 20.32, 2.15, 2792600, 0

### Stage 3 proof validation history

The first C13 clean build reached the full physical membership and schedule theorems. Main initially failed at the default elaboration recursion limit for the power 522. The revised C13-only module raises the recursion and literal exponentiation limits. An isolated remote Main elaboration then exited 0 with standard axioms. The final project and emitter include these two options. The certificate, theorem statements and independent count are identical.

### Stage 3 authoritative evidence

The C13 root gain over the 522D Inan benchmark is exactly the difference of their 522nd roots, approximately 9.59531524913762544 × 10^-7. GNU time results below give wall seconds / user seconds / system seconds / peak child RSS in KiB / exit. The 94 module replays ran three at once within the common affinity cap. The group peak is the GNU time maximum, not a sum of concurrent RSS values.

- Clean build: 254.50 / 659.74 / 57.96 / 9073552 / 0
- All 94 replays, concurrent group: 243.18 / 270.96 / 455.91 / 6717480 / 0
- 01-adjacent: 108.26 / 221.29 / 9.05 / 7873032 / 1
- 02-m-plus-one: 178.95 / 361.63 / 15.89 / 9075204 / 1
- 03-restored: 26.38 / 53.75 / 3.99 / 3018044 / 0

Verbatim axiom transcript for C13:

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
