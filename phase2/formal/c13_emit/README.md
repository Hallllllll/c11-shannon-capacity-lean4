# C13 certificate emitter

From the Phase 2 package root, using Python 3.11 or later, generate into a new directory.

```sh
python3 -B formal/c13_emit/generate.py \
  --certificate stage3/c13/candidate.json \
  --out /path/to/new/c13-project
```

The release project in `../../stage3/c13/project/` was produced by this generator. Use a fresh output directory when reproducing it. Each invocation generates two separate projects, checks their file inventories, compares every file byte for byte, and installs the result only after both checks pass. The standalone generated project includes the three exact input files, the Lean toolchain and Lake manifest, all reachable local imports and their Lake library targets, a topological list of modules, and SHA-256 hashes. Python generation uses the workspace’s existing `formal/generate.py`, `Main.lean.in`, predecessor source pins, and a hash-pinned snapshot of the proof owner’s four `formal/c13/` modules under `base_modules/`. This snapshot lets the winner regenerate even as the proof owner continues development.

The default optimized revision reproduces the release project. The SHA-256 of its source manifest is `feaee119b1dbdfc0a25cac3555fb65813ae84638a15d9b49bee4ae1d7519f442`. The optional initial revision evaluates the same fixed forbidden differences in a different order.

## Inputs and arithmetic

The cardinality and dimension of the incumbent come from the exact bytes of `baseline/stage3/c13.json`, pinned to `210af2b9df5cd2e5f2cf54d05dfa7b37770e6da60e8eab9e62ee289a484ea316`. The default physical-base reference is `measurements/stage3/c13/c13-tables.json`, pinned to `cc20017fed18300254d41f592995e9d0d8e8070adee35518bc9beef2b84efc4a`. Its `base_syndromes` identify the two measured base witnesses. The schedule, separation matrix and rectangle tables come from the candidate. Its SHA-256 is `129dccbb210c388c7e316980fe6afaf89a0e0e020d128a14c764ac3531074568`.

For incumbent count and degree (B,e), candidate (M,d) and rational (p/q), both generator and generated Lean theorem check the two strict inequalities

```text
B × q^e < p^e          p^d < M × q^d
```

The final candidate pins `6302931318599290/1000000000000000` and `d = e = 522`. If a draft omits the rational, the emitter finds a strict interior decimal using only integers. An explicit `--rational P/Q` must agree with any certificate declaration. The public declarations in `OddCycle.Certificate` are `integer_comparison`, `independence`, `exists_code`, `root_bound`, and `comparison_bound`. The last theorem includes the literal incumbent, candidate, dimensions and rational and concludes the candidate root is at most `theta 13`. `Main.lean` prints the axioms of these theorems and of the concrete base blocks and physical membership theorems.

The alphabet size is read from the separation matrix. Each internal table has one row per label and each terminal table one row. Children can use different dimensions and weights. A new label may have an empty base row and gain words in the schedule. For other physical witnesses, supply `--base-witness FILE --witness-sha256 HEX` with matching named, ordered syndrome rows. The C13 incumbent pin is fixed for every comparison.

## Physical witness and coordinate convention

Each JSON vertex is a BPZ big-endian base-13 integer with digits `(a,b,c,d,e,f)`. Its syndrome has digits `(b-2a,d+2c,e,f-a)` modulo 13. Within a fibre the free coordinate is `k = 13*a+c`. The emitter groups the actual IDs by syndrome and free coordinate, rejects duplicate or missing IDs, and compares each sorted syndrome row with the measured pin. A label row represents a set, so sorting within fibres preserves membership.

`Physical/Part*.lean` stores the input IDs in this order. Every named fibre carries a Lean equality between its literal list and the 169 values of BPZ `enc` on that syndrome. `PhysicalBindings.lean` maps each label in each base to these witnesses. For both bases, `block_membership` states that the image of a bounded physical ID belongs to the actual seed block at a label exactly when the ID occurs in the corresponding literal lists. `CapC13.codeEquiv` uses least-significant-first indexing for the function `Fin 6 → Fin 13`. It sends the six digits to coordinates `(f,e,d,c,b,a)`. The graph isomorphism `C13Base.powerIso` proves this fixed permutation preserves adjacency.

The final data have 746 unique fibres, each with 169 distinct IDs. Each base has nine nonempty rows and 127,088 vertex occurrences across labels. The flat sum-of-products evaluator starts with actual physical row lengths. A separate prefix recurrence starts with 169 times each pinned syndrome-row length, and tracks counts of R1 and Rf leaves independently. All output label weights and dimensions agree across all 53 nodes. The root has 47 R1 leaves and 40 Rf leaves. The project contains 8,623 words and 94 Lean modules. `generation.json` gives the exact root integer.

## Remote replay and audit locations

On the designated remote build host with the pinned dependencies available, use a clean project build directory.

```bash
set -euo pipefail
sha256sum -c sources.sha256
lake build Main
while IFS= read -r module; do
  lake env leanchecker --verbose "$module"
done < modules.txt
lake env lean Main.lean
```

The physical-base audit can target `Base0.rowData` (R1) in `Data.lean`, starting at line 13. Within-row independence is `Base0.hi` at line 105. The final-count audit can target `M` in `Schedule.lean` at line 536, checked by `countFinal` at line 537. For a regenerated project with different inputs, locate the declarations by name. The two physical-to-block equivalences are `Base0.block_membership` and `Base1.block_membership`.

The arithmetic and source-regeneration checks succeed locally. Full Lean build, per-module kernel replay and audit outcomes are recorded by the remote build owner.
