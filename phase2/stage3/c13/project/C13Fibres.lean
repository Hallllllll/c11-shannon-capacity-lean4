/-
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/

import C13Geometry

namespace ShannonBounds
namespace BaseC13

set_option maxRecDepth 4000000
set_option maxHeartbeats 1000000

/-! ### Fibres -/

/-- The `sigma`-fibre over `s`, i.e. the `K`-orbit of any word of syndrome `s`. -/
def Fib (s : Nat) : Finset Code := (Finset.range 169).image (fun k => toCode (enc s k))

lemma mem_Fib {s : Nat} (hs : s < 28561) (u : Code) : u ∈ Fib s ↔ syn u.val = s := by
  constructor
  · intro h
    obtain ⟨k, -, hku⟩ := Finset.mem_image.mp h
    rw [← hku]
    show syn ((toCode (enc s k)).val) = s
    rw [toCode_val (enc_lt s k), syn_enc hs]
  · intro h
    refine Finset.mem_image.mpr ⟨kap u.val, Finset.mem_range.mpr (kap_lt _), ?_⟩
    rw [← h, enc_syn_kap u.isLt, toCode_self]

/-- **Every fibre has exactly `|K| = 169` elements.** -/
lemma card_Fib (s : Nat) : (Fib s).card = 169 := by
  rw [Fib, Finset.card_image_of_injOn, Finset.card_range]
  intro k1 h1 k2 h2 he
  have e1 := congrArg Fin.val he
  rw [toCode_val (enc_lt s k1), toCode_val (enc_lt s k2)] at e1
  rw [← kap_enc s (Finset.mem_range.mp h1), ← kap_enc s (Finset.mem_range.mp h2), e1]

lemma disjoint_Fib {s s' : Nat} (hs : s < 28561) (hs' : s' < 28561) (h : s ≠ s') :
    Disjoint (Fib s) (Fib s') := by
  rw [Finset.disjoint_left]
  intro u h1 h2
  exact h (((mem_Fib hs u).mp h1).symm.trans ((mem_Fib hs' u).mp h2))

/-- The union of the fibres over a list of syndromes. -/
def Pre (Sr : List Nat) : Finset Code := Sr.toFinset.biUnion Fib

lemma mem_Pre {Sr : List Nat} (hb : ∀ s ∈ Sr, s < 28561) (u : Code) :
    u ∈ Pre Sr ↔ syn u.val ∈ Sr := by
  rw [Pre, Finset.mem_biUnion]
  constructor
  · rintro ⟨s, hs, hu⟩
    rw [List.mem_toFinset] at hs
    rw [(mem_Fib (hb s hs) u).mp hu]
    exact hs
  · intro h
    exact ⟨syn u.val, List.mem_toFinset.mpr h, (mem_Fib (hb _ h) u).mpr rfl⟩

/-- **`|sigma^{-1}(Sr)| = 169 * |Sr|`.**  Cardinality by counting cosets. -/
lemma card_Pre {Sr : List Nat} (hb : ∀ s ∈ Sr, s < 28561) (hn : Sr.Nodup) :
    (Pre Sr).card = 169 * Sr.length := by
  rw [Pre, Finset.card_biUnion, Finset.sum_congr rfl (fun s _ => card_Fib s),
    Finset.sum_const, smul_eq_mul, List.toFinset_card_of_nodup hn, Nat.mul_comm]
  intro s hs s' hs' hne
  exact disjoint_Fib (hb s (List.mem_toFinset.mp hs)) (hb s' (List.mem_toFinset.mp hs')) hne

end BaseC13
end ShannonBounds
