# C13 syndrome-fibre base for typed substitution

`C13Base.block` constructs a six-coordinate `OddCycle.Block` from a list of four-digit syndrome IDs for every label. Its weight at label `a` is exactly `169 * (rows a).length`. A 522-dimensional schedule can pass this block directly to the stage 1 `Block.join` and `Block.finish`. Both constructors are generic in the cycle order.

## Interface

Copy the four top-level modules in this directory into the Lean 4.36.0 project that supplies `Composition`, `Spec`, `CheckedTable`, and the ported `ShannonBounds` modules. Give each module a Lake `lean_lib` entry. Import `C13Base`. For `A := Fin 85`, define `rows : A → List Nat` from one measured base and `sep : A → A → Bool` from the supplied separation matrix. Instantiate once each for `R1` and `Rf`.

```lean
open OddCycle

-- rows and sep here are the emitter's concrete definitions.
theorem hv : ∀ a, C13Base.validRow (rows a) = true := by decide
theorem hi : ∀ a, C13Base.inside (rows a) = true := by decide
theorem hc : ∀ a b, sep a b = true →
    C13Base.between (rows a) (rows b) = true := by decide

def seed : Block 13 sep 6 (fun a => 169 * (rows a).length) :=
  C13Base.block sep rows hv hi hc
```

For a literal weight table, prove `hw : ∀ a, 169 * (rows a).length = weights a` by reduction, then use `⟨seed.family, fun a => (seed.sizes a).trans (hw a)⟩`. Empty base rows are permitted. `OddCycle.C13Base.mem_block` identifies membership of a physical code in the transported family with membership of its syndrome in the corresponding label row.

## Geometry and proof cost

The input uses big-endian base-13 words. For physical digits `(a,b,c,d,e,f)` the syndrome is `(b-2a, d+2c, e, f-a)` modulo 13. Pack these four digits big-endian in the range 0 through 28560. Conversely, write the syndrome as `(p,q,r,t)`. For each of the 169 choices of `a,c`, the fibre contains the physical word `(a,p+2a,c,q-2c,r,t+a)` modulo 13. `CapC13.codeEquiv` uses least-significant-first function indices for the graph vertices. This fixed permutation applies uniformly, and the graph isomorphism proves adjacency preservation.

The BPZ source revision is `aa21eeb12b75b0413d3fa9fb4208b5d0bf2c4d65` in `spectra-research/shannon-capacity-lean`, Apache-2.0, by Pjotr Buys, Sven Polak and Jeroen Zuiddam. The local source is under `work/upstream_profiles_20261127/shannon-capacity-lean/ShannonBounds/`. Retain the predecessor's LICENSE and BPZ attribution.

| Upstream file | Reusable result | Use here |
| --- | --- | --- |
| BaseC13Data | `syn_enc`, `kap_enc`, `enc_syn_kap` | Explicit bijection between a syndrome plus a free two-digit parameter and a physical code |
| BaseC13Sets | `mem_Pre`, `card_Fib`, `card_Pre` | Exact membership and cardinality for arbitrary bounded duplicate-free syndrome lists |
| BaseC13Data | `mem_nb`, `syn_tadd` | Every conflicting word is a translated offset, and the syndrome map respects translation |
| BaseC13Data, BaseC13Sets | `syn_of_conflict`, `indep_of_syn_gen`, `indepPre` | Generic upstream proof route through the literal 482-element Delta list. Its offset-coverage proof uses native evaluation upstream |
| CycleC13, CapC13 | `G6_iso`, `Cyc_eq_cycleGraph` | Transport the result to Mathlib's cycle graph in the existing capacity specification |

The port keeps the general fibre and graph arguments. Its fixed kernel reflection checks all 729 physical offsets once. The possible projected offsets factor into 23 possible pairs `(p,t)`, seven values of `q`, and three values of `r`. Three small integer masks implement membership. The predicate excludes syndrome zero, so the same coverage theorem also proves that no nonzero confusable physical offset lies in the kernel. Candidate checks use componentwise syndrome subtraction. Within one label they exclude all forbidden differences. Across labels declared separated they additionally exclude equal syndrome IDs, since a common fibre contains the same physical words on both sides.

For input `measurements/stage3/c13/c13-tables.json` with SHA-256 `cc20017fed18300254d41f592995e9d0d8e8070adee35518bc9beef2b84efc4a`, each of the two bases has 746 distinct syndrome IDs, 752 listed occurrences, nine nonempty rows, and 85 labels. Per base the checks make 246,882 ordered within-row comparisons and 57,326 ordered comparisons across required label pairs. The optional explicit physical-membership bindings can enumerate the IDs once per fibre. Independence and separation use only the quotient checks.

## Remote base smoke, 2026-11-27

Lean 4.36.0 built `Data`, `PhysicalWitness`, and `PhysicalBindings`, including all 24 physical-fibre modules, against the isolated build tree and pinned dependencies. The emitted `Data` target took 159 seconds and `PhysicalBindings` took 3.2 seconds. The 32 base-related Lean source files matched the emitter's winner project byte for byte. The winner project's `sources.sha256` file had SHA-256 `bb139da43c58f68309260b7c9f131a2952b85354a477881f7a6678d077f56ed1`. The generic `C13Base.lean` had SHA-256 `06a619eee1bb1f1b62fb1b077124477fdae5997ed8c39ded2b23f51c5115f936`.

Six individual `lake env leanchecker --verbose` replays exited successfully, for `C13Geometry`, `C13Fibres`, `C13Graph`, `C13Base`, `Data`, and `PhysicalBindings`. The six axiom queries for the generic block and membership theorem and both concrete blocks and membership theorems each returned only `propext`, `Classical.choice`, and `Quot.sound`. These measurements cover the dimension-six base interface and the emitted R1/Rf base families.
