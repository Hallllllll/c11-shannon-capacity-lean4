/-
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/
/-
# `G6` really is `C13^(box 6)`
-/
import C13Geometry
import ShannonBounds.Flatten
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Algebra.BigOperators.Fin

namespace ShannonBounds
namespace BaseC13

/-- The 13-cycle. -/
def Cyc13 : SimpleGraph (Fin 13) where
  Adj a b := (a.val + 1) % 13 = b.val ∨ (b.val + 1) % 13 = a.val
  symm := ⟨by
    intro a b h
    exact h.symm⟩
  loopless := ⟨by decide⟩

instance decCyc13 : DecidableRel Cyc13.Adj := fun a b =>
  inferInstanceAs (Decidable ((a.val + 1) % 13 = b.val ∨ (b.val + 1) % 13 = a.val))

def coord (m : Nat) (u : Code) : Fin 13 := ⟨dgt m u, dgt_lt m u⟩

lemma sconf_iff_conflict (a b : Fin 13) : sconf a.val b.val = true ↔ conflict Cyc13 a b := by
  revert a b
  decide

/-- **`G6` is `C13^(box 6)`.** -/
lemma conflict_G6_iff_coords (u v : Code) :
    conflict G6 u v ↔
      (conflict Cyc13 (coord 1 u) (coord 1 v) ∧
       conflict Cyc13 (coord 13 u) (coord 13 v) ∧
       conflict Cyc13 (coord 169 u) (coord 169 v) ∧
       conflict Cyc13 (coord 2197 u) (coord 2197 v) ∧
       conflict Cyc13 (coord 28561 u) (coord 28561 v) ∧
       conflict Cyc13 (coord 371293 u) (coord 371293 v)) := by
  have key : ∀ m : Nat,
      (sconf (dgt m u) (dgt m v) = true) ↔ conflict Cyc13 (coord m u) (coord m v) :=
    fun m => sconf_iff_conflict (coord m u) (coord m v)
  rw [conflict_G6, wconf_eq]
  simp only [Bool.and_eq_true, key]
  tauto

end BaseC13
end ShannonBounds

namespace ShannonBounds
namespace CapC13

open BaseC13 SimpleGraph

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 10000000
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

/-- Base-13 digit expansion `Fin 4826809 ≃ (Fin 6 → Fin 13)`. -/
def codeEquiv : Code ≃ (Fin 6 → Fin 13) := (@finFunctionFinEquiv 13 6).symm

lemma codeEquiv_apply (u : Code) (i : Fin 6) :
    (codeEquiv u i : ℕ) = u.val / 13 ^ (i : ℕ) % 13 := rfl

lemma codeEquiv_coord_pow (u : Code) (i : Fin 6) :
    codeEquiv u i = coord (13 ^ (i : ℕ)) u := by
  apply Fin.ext
  exact codeEquiv_apply u i

lemma forall_coord_iff (u v : Code) :
    (∀ i : Fin 6, conflict Cyc13 (codeEquiv u i) (codeEquiv v i)) ↔
      (conflict Cyc13 (coord 1 u) (coord 1 v) ∧
       conflict Cyc13 (coord 13 u) (coord 13 v) ∧
       conflict Cyc13 (coord 169 u) (coord 169 v) ∧
       conflict Cyc13 (coord 2197 u) (coord 2197 v) ∧
       conflict Cyc13 (coord 28561 u) (coord 28561 v) ∧
       conflict Cyc13 (coord 371293 u) (coord 371293 v)) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [codeEquiv_coord_pow] using h 0
    · simpa [codeEquiv_coord_pow] using h 1
    · simpa [codeEquiv_coord_pow] using h 2
    · simpa [codeEquiv_coord_pow] using h 3
    · simpa [codeEquiv_coord_pow] using h 4
    · simpa [codeEquiv_coord_pow] using h 5
  · intro h i
    rw [codeEquiv_coord_pow u i, codeEquiv_coord_pow v i]
    fin_cases i
    · simpa using h.1
    · simpa using h.2.1
    · simpa using h.2.2.1
    · simpa using h.2.2.2.1
    · simpa using h.2.2.2.2.1
    · simpa using h.2.2.2.2.2

/-- **`G6 ≃g strongPower Cyc13 6`.** -/
def G6_iso : G6 ≃g strongPower Cyc13 6 where
  toEquiv := codeEquiv
  map_rel_iff' := by
    intro u v
    have hc : conflict (strongPower Cyc13 6) (codeEquiv u) (codeEquiv v) ↔ conflict G6 u v := by
      rw [conflict_strongPower, conflict_G6_iff_coords]
      exact forall_coord_iff u v
    constructor
    · rintro ⟨hne, h⟩
      have hne' : u ≠ v := fun huv => hne (by rw [huv])
      rcases hc.mp (Or.inr ⟨hne, h⟩) with heq | hadj
      · exact absurd heq hne'
      · exact hadj
    · rintro ⟨hne, h⟩
      rcases hc.mpr (Or.inr ⟨hne, h⟩) with heq | hadj
      · exact absurd (codeEquiv.injective heq) hne
      · exact hadj

/-- **`Cyc` is Mathlib's cycle graph.** -/
theorem Cyc_eq_cycleGraph : Cyc13 = SimpleGraph.cycleGraph 13 := by
  ext a b
  revert a b
  decide

end CapC13
end ShannonBounds
