import C13Fibres
import C13Graph
import Composition

namespace OddCycle.C13Base

open ShannonBounds ShannonBounds.BaseC13

/-- Componentwise target minus source in the BPZ four-digit, big-endian format. -/
def subSyn (target source : Nat) : Nat :=
  packS ((target / 2197 % 13 + 13 - source / 2197 % 13) % 13)
    ((target / 169 % 13 + 13 - source / 169 % 13) % 13)
    ((target / 13 % 13 + 13 - source / 13 % 13) % 13)
    ((target % 13 + 13 - source % 13) % 13)

private theorem undo {a b : Nat} (ha : a < 13) (hb : b < 13) :
    ((a + b) % 13 + 13 - a) % 13 = b := by omega

private theorem sub_add (s e : Nat) (he : e < 28561) : subSyn (addSyn s e) s = e := by
  have lt13 (x : Nat) : x % 13 < 13 := Nat.mod_lt _ (by decide)
  simp only [subSyn, addSyn, packS_0 (lt13 _) (lt13 _) (lt13 _) (lt13 _),
    packS_1 (lt13 _) (lt13 _) (lt13 _) (lt13 _),
    packS_2 (lt13 _) (lt13 _) (lt13 _) (lt13 _),
    packS_3 (lt13 _) (lt13 _) (lt13 _) (lt13 _), undo (lt13 _) (lt13 _)]
  unfold packS
  omega

/-- The possible (p,t), q and r components of an offset syndrome factor.
The all-zero syndrome is omitted. Coverage is certified below on actual offsets. -/
def forbidden (e : Nat) : Bool :=
  (0x1003 : Nat).testBit (e / 13 % 13) &&
  (0x1c0f : Nat).testBit (e / 169 % 13) &&
  (0x1803c00e0040000000000000000000003801e00f003 : Nat).testBit
    (13 * (e / 2197 % 13) + e % 13) && e != 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem offset_coverage :
    offWords.all (fun o => (o == 0) || forbidden (syn o)) = true := by decide

/-- Witness the syndrome obstruction for every distinct conflicting physical pair. -/
theorem conflict_forbidden (x y : BaseC13.Code) (hne : x ≠ y) (hc : G6.Adj x y) :
    forbidden (subSyn (syn y.val) (syn x.val)) = true := by
  obtain ⟨o, ho, ht⟩ := List.mem_map.mp (mem_nb x.val y.val y.isLt hc.2)
  have hcovered := List.all_eq_true.mp offset_coverage o ho
  rcases Bool.or_eq_true_iff.mp hcovered with hz | hp
  · have hzero : o = 0 := by simpa using hz
    subst o
    exact (hne (Fin.ext ((tadd_zero x.val x.isLt).symm.trans ht))).elim
  · rw [← ht, syn_tadd, sub_add _ _ (syn_lt _)]
    exact hp

/-- Test the sparse r-coordinate first, without packing the difference.
The later coordinates are evaluated only for surviving pairs. -/
def blocked (s t : Nat) : Bool :=
  let diff (k : Nat) := (t / k % 13 + 13 - s / k % 13) % 13
  (0x1003 : Nat).testBit (diff 13) &&
  (0x1c0f : Nat).testBit (diff 169) &&
  (0x1803c00e0040000000000000000000003801e00f003 : Nat).testBit
    (13 * diff 2197 + diff 1) && subSyn t s != 0

private theorem blocked_eq (s t : Nat) : blocked s t = forbidden (subSyn t s) := by
  have lt13 (x : Nat) : x % 13 < 13 := Nat.mod_lt _ (by decide)
  simp only [blocked, forbidden, subSyn, Nat.div_one,
    packS_0 (lt13 _) (lt13 _) (lt13 _) (lt13 _),
    packS_1 (lt13 _) (lt13 _) (lt13 _) (lt13 _),
    packS_2 (lt13 _) (lt13 _) (lt13 _) (lt13 _),
    packS_3 (lt13 _) (lt13 _) (lt13 _) (lt13 _)]

def validRow (r : List Nat) : Bool :=
  r.all (fun s => decide (s < 28561)) && decide r.Nodup

def inside (r : List Nat) : Bool :=
  r.all fun s => r.all fun t => !(blocked s t)

def between (r u : List Nat) : Bool :=
  r.all fun s => u.all fun t => (s != t) && !(blocked s t)

private theorem row_bound {r : List Nat} (hr : validRow r = true) : ∀ s ∈ r, s < 28561 := by
  have h := (Bool.and_eq_true_iff.mp hr).1
  simpa using List.all_eq_true.mp h

private theorem row_nodup {r : List Nat} (hr : validRow r = true) : r.Nodup := by
  simpa using (Bool.and_eq_true_iff.mp hr).2

variable {A : Type} [Fintype A] (sep : A → A → Bool) (rows : A → List Nat)
    (valid : ∀ a, validRow (rows a) = true)
    (hi : ∀ a, inside (rows a) = true)
    (hc : ∀ a b, sep a b = true → between (rows a) (rows b) = true)

def families : Realisation A sep G6 where
  P a := Pre (rows a)
  hindep := by
    intro a x hx y hy hne hadj
    have sx := (mem_Pre (row_bound (valid a)) x).mp hx
    have sy := (mem_Pre (row_bound (valid a)) y).mp hy
    have test := List.all_eq_true.mp (List.all_eq_true.mp (hi a) _ sx) _ sy
    simpa [blocked_eq, conflict_forbidden x y hne hadj] using test
  hsep := by
    intro a b hab x hx y hy hconf
    have sx := (mem_Pre (row_bound (valid a)) x).mp hx
    have sy := (mem_Pre (row_bound (valid b)) y).mp hy
    have test := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp (hc a b hab) _ sx) _ sy)
    rcases hconf with rfl | hadj
    · simpa using test.1
    · simpa [blocked_eq, conflict_forbidden x y hadj.1 hadj] using test.2

/-- The graph transport keeps BPZ's base-13 digit equivalence as its vertex map. -/
def powerIso : G6 ≃g Power 13 6 where
  toEquiv := CapC13.codeEquiv
  map_rel_iff' := by
    intro x y
    change (SimpleGraph.strongPower (SimpleGraph.cycleGraph 13) 6).Adj
      (CapC13.codeEquiv x) (CapC13.codeEquiv y) ↔ G6.Adj x y
    rw [← CapC13.Cyc_eq_cycleGraph]
    exact CapC13.G6_iso.map_rel_iff

/-- Seed for the heterogeneous substitution schedule in physical dimension six. -/
def block : Block 13 sep 6 (fun a => 169 * (rows a).length) := by
  refine ⟨(families sep rows valid hi hc).mapIso powerIso, ?_⟩
  intro a
  rw [Realisation.w_mapIso]
  exact card_Pre (row_bound (valid a)) (row_nodup (valid a))

/-- Exact physical membership for an integer word decoded by BPZ's digit equivalence. -/
theorem mem_block (a : A) (x : BaseC13.Code) :
    CapC13.codeEquiv x ∈ (block sep rows valid hi hc).family.P a ↔ syn x.val ∈ rows a := by
  change powerIso x ∈ (Pre (rows a)).image powerIso ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, he⟩
    exact (mem_Pre (row_bound (valid a)) x).mp (powerIso.injective he ▸ hy)
  · intro hs
    exact ⟨x, (mem_Pre (row_bound (valid a)) x).mpr hs, rfl⟩

#print axioms block
#print axioms mem_block

end OddCycle.C13Base
