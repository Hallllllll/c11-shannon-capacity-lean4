import ShannonBounds.Layered
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! A list certificate for a family of sets in the third strong power of the 11-cycle.
Each entry represents the word with least significant base-11 digit first.
The Boolean obligations only traverse entries in the supplied lists. -/

namespace OddCycle.CheckedBase

open ShannonBounds

abbrev G := SimpleGraph.strongPower (SimpleGraph.cycleGraph 11) 3

private def digit (n : Nat) : Fin 11 := ⟨n % 11, Nat.mod_lt _ (by decide)⟩

/-- The three base-11 digits, in increasing order of significance. -/
def decode (n : Nat) (i : Fin 3) : Fin 11 :=
  match i.val with
  | 0 => digit n
  | 1 => digit (n / 11)
  | _ => digit (n / 121)

theorem decode_injOn : Set.InjOn decode {n | n < 1331} := by
  intro x hx y hy h
  change x < 1331 at hx
  change y < 1331 at hy
  have h₀ : x % 11 = y % 11 := congrArg Fin.val (congrFun h 0)
  have h₁ : x / 11 % 11 = y / 11 % 11 := congrArg Fin.val (congrFun h 1)
  have h₂ : x / 121 % 11 = y / 121 % 11 := congrArg Fin.val (congrFun h 2)
  omega

private def digitApart (x y : Nat) : Bool :=
  let d := (x + 11 - y) % 11
  decide (2 ≤ d) && decide (d ≤ 9)

private theorem digitApart_sound : ∀ x y : Fin 11, digitApart x.val y.val = true →
    ¬ (x = y ∨ (SimpleGraph.cycleGraph 11).Adj x y) := by decide

def apart (x y : Nat) : Bool :=
  digitApart (x % 11) (y % 11) ||
  digitApart (x / 11 % 11) (y / 11 % 11) ||
  digitApart (x / 121 % 11) (y / 121 % 11)

theorem apart_sound {x y : Nat} (h : apart x y = true) :
    ¬ conflict G (decode x) (decode y) := by
  intro hc
  have close (i : Fin 3) :
      decode x i = decode y i ∨ (SimpleGraph.cycleGraph 11).Adj (decode x i) (decode y i) := by
    rcases hc with he | ha
    · exact Or.inl (congrFun he i)
    · exact ha.2 i
  simp only [apart, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact digitApart_sound _ _ h (close 0)
  · exact digitApart_sound _ _ h (close 1)
  · exact digitApart_sound _ _ h (close 2)

/-- Check every code is in range, codes occur once, and distinct row entries are apart. -/
def inside (xs : List Nat) : Bool :=
  xs.all (fun x => decide (x < 1331)) && decide xs.Nodup &&
    xs.all (fun x => xs.all (fun y => x == y || apart x y))

/-- Check all ordered pairs in the Cartesian product, including equal entries. -/
def between (xs ys : List Nat) : Bool :=
  xs.all fun x => ys.all fun y => apart x y

theorem inside_spec {xs : List Nat} (h : inside xs = true) :
    ((∀ x ∈ xs, x < 1331) ∧ xs.Nodup) ∧
    ∀ x ∈ xs, ∀ y ∈ xs, x = y ∨ apart x y = true := by
  simpa [inside, List.all_eq_true] using h

variable {A : Type*} [Fintype A]

/-- Interpret checked literal rows as independent, pairwise separated where required. -/
def realise (sep : A → A → Bool) (rows : A → List Nat)
    (hi : ∀ a, inside (rows a) = true)
    (hc : ∀ a b, sep a b = true → between (rows a) (rows b) = true) :
    Realisation A sep G where
  P a := (rows a).toFinset.image decode
  hindep := by
    intro a f hf g hg hne hadj
    simp only [Finset.mem_coe, Finset.mem_image, List.mem_toFinset] at hf hg
    obtain ⟨x, hx, rfl⟩ := hf
    obtain ⟨y, hy, rfl⟩ := hg
    rcases (inside_spec (hi a)).2 x hx y hy with he | h
    · exact hne (congrArg decode he)
    · exact apart_sound h (Or.inr hadj)
  hsep := by
    intro a b hab f hf g hg h
    simp only [Finset.mem_image, List.mem_toFinset] at hf hg
    obtain ⟨x, hx, rfl⟩ := hf
    obtain ⟨y, hy, rfl⟩ := hg
    have hh := hc a b hab
    simp only [between, List.all_eq_true] at hh
    exact apart_sound (hh x hx y hy) h

@[simp] theorem realise_w (sep : A → A → Bool) (rows : A → List Nat)
    (hi : ∀ a, inside (rows a) = true)
    (hc : ∀ a b, sep a b = true → between (rows a) (rows b) = true) (a : A) :
    (realise sep rows hi hc).w a = (rows a).length := by
  have h := (inside_spec (hi a)).1
  change ((rows a).toFinset.image decode).card = _
  rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup h.2]
  intro x hx y hy
  exact decode_injOn (h.1 _ (List.mem_toFinset.mp hx)) (h.1 _ (List.mem_toFinset.mp hy))

end OddCycle.CheckedBase
