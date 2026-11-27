/-
Copyright (c) 2026 Pjotr Buys, Sven Polak, Jeroen Zuiddam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pjotr Buys, Sven Polak, Jeroen Zuiddam
-/
import ShannonBounds.Lift

/-! Candidate-independent syndrome geometry extracted from BPZ BaseC13Data. -/

set_option maxRecDepth 4000000
set_option maxHeartbeats 1000000

namespace ShannonBounds
namespace BaseC13

/-- Words of `C13^6`, encoded in base 13. -/
abbrev Code := Fin 4826809

/-! ### The coordinate conflict test -/

def sconf (a b : Nat) : Bool := (a + 14 - b) % 13 <= 2

theorem sconf_symm : ∀ a < 13, ∀ b < 13, sconf a b = sconf b a := by decide
theorem sconf_refl : ∀ a < 13, sconf a a = true := by decide

/-- The three admissible cyclic offsets, as residues mod 13. -/
def ds : List Nat := [12, 0, 1]

theorem sconf_cases : ∀ a < 13, ∀ b < 13,
    sconf a b = true → ds.any (fun i => b == (a + i) % 13) = true := by decide

/-! ### Conflict in `C13^(box 6)` -/

def wconfN (u v : Nat) : Bool :=
  sconf (u / 1 % 13) (v / 1 % 13) && sconf (u / 13 % 13) (v / 13 % 13) &&
    sconf (u / 169 % 13) (v / 169 % 13) && sconf (u / 2197 % 13) (v / 2197 % 13) &&
    sconf (u / 28561 % 13) (v / 28561 % 13) && sconf (u / 371293 % 13) (v / 371293 % 13)

def dgt (m : Nat) (u : Code) : Nat := u.val / m % 13

lemma dgt_lt (m : Nat) (u : Code) : dgt m u < 13 := Nat.mod_lt _ (by decide)

def wconf (u v : Code) : Bool := wconfN u.val v.val

lemma wconf_eq (u v : Code) :
    wconf u v = (sconf (dgt 1 u) (dgt 1 v) && sconf (dgt 13 u) (dgt 13 v) &&
      sconf (dgt 169 u) (dgt 169 v) && sconf (dgt 2197 u) (dgt 2197 v) &&
      sconf (dgt 28561 u) (dgt 28561 v) && sconf (dgt 371293 u) (dgt 371293 v)) := rfl

theorem wconfN_symm (u v : Nat) : wconfN u v = wconfN v u := by
  have h : ∀ m : Nat, sconf (u / m % 13) (v / m % 13) = sconf (v / m % 13) (u / m % 13) :=
    fun m => sconf_symm _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide))
  simp only [wconfN, h]

lemma wconf_symm (u v : Code) : wconf u v = wconf v u := wconfN_symm u.val v.val

theorem wconfN_refl (u : Nat) : wconfN u u = true := by
  have h : ∀ m : Nat, sconf (u / m % 13) (u / m % 13) = true :=
    fun m => sconf_refl _ (Nat.mod_lt _ (by decide))
  simp only [wconfN, h]
  rfl

lemma wconf_refl (u : Code) : wconf u u = true := wconfN_refl u.val

/-- `C13^(box 6)`. -/
def G6 : SimpleGraph Code where
  Adj u v := u ≠ v ∧ wconf u v = true
  symm := ⟨by
    intro u v h
    exact ⟨h.1.symm, by rw [wconf_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance decG6 : DecidableRel G6.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ wconf u v = true))

lemma conflict_G6 (u v : Code) : conflict G6 u v ↔ wconf u v = true := by
  constructor
  · rintro (rfl | ⟨-, h⟩)
    · exact wconf_refl u
    · exact h
  · intro h
    by_cases huv : u = v
    · exact Or.inl huv
    · exact Or.inr ⟨huv, h⟩

/-! ### Digit reconstruction and the translation action

`mk6` assembles six base-13 digits into a word; `tadd` and `tsub` are coordinatewise
addition and subtraction mod 13, i.e. the translation action of `Z_13^6` on itself. -/

def mk6 (a b c d e f : Nat) : Nat := (((((a * 13 + b) * 13 + c) * 13 + d) * 13 + e) * 13 + f)

theorem recon6 (v : Nat) (h : v < 4826809) :
    mk6 (v / 371293 % 13) (v / 28561 % 13) (v / 2197 % 13) (v / 169 % 13)
      (v / 13 % 13) (v / 1 % 13) = v := by
  unfold mk6; omega

theorem mk6_lt {a b c d e f : Nat} (ha : a < 13) (hb : b < 13) (hc : c < 13) (hd : d < 13) (he : e < 13)
    (hf : f < 13) : mk6 a b c d e f < 4826809 := by unfold mk6; omega

theorem mk6_5 {a b c d e f : Nat} (ha : a < 13) (hb : b < 13) (hc : c < 13) (hd : d < 13) (he : e < 13)
    (hf : f < 13) : mk6 a b c d e f / 371293 % 13 = a := by unfold mk6; omega

theorem mk6_4 {a b c d e f : Nat} (_ha : a < 13) (hb : b < 13) (hc : c < 13) (hd : d < 13) (he : e < 13)
    (hf : f < 13) : mk6 a b c d e f / 28561 % 13 = b := by unfold mk6; omega

theorem mk6_3 {a b c d e f : Nat} (_ha : a < 13) (_hb : b < 13) (hc : c < 13) (hd : d < 13) (he : e < 13)
    (hf : f < 13) : mk6 a b c d e f / 2197 % 13 = c := by unfold mk6; omega

theorem mk6_2 {a b c d e f : Nat} (_ha : a < 13) (_hb : b < 13) (_hc : c < 13) (hd : d < 13) (he : e < 13)
    (hf : f < 13) : mk6 a b c d e f / 169 % 13 = d := by unfold mk6; omega

theorem mk6_1 {a b c d e f : Nat} (_ha : a < 13) (_hb : b < 13) (_hc : c < 13) (_hd : d < 13) (he : e < 13)
    (hf : f < 13) : mk6 a b c d e f / 13 % 13 = e := by unfold mk6; omega

theorem mk6_0 {a b c d e f : Nat} (_ha : a < 13) (_hb : b < 13) (_hc : c < 13) (_hd : d < 13) (_he : e < 13)
    (hf : f < 13) : mk6 a b c d e f / 1 % 13 = f := by unfold mk6; omega

/-- coordinatewise addition mod 13: the translation action of `Z_13^6` -/
def tadd (u t : Nat) : Nat :=
  mk6 ((u / 371293 % 13 + t / 371293 % 13) % 13) ((u / 28561 % 13 + t / 28561 % 13) % 13)
      ((u / 2197 % 13 + t / 2197 % 13) % 13) ((u / 169 % 13 + t / 169 % 13) % 13)
      ((u / 13 % 13 + t / 13 % 13) % 13) ((u / 1 % 13 + t / 1 % 13) % 13)

private theorem ml (x : Nat) : x % 13 < 13 := Nat.mod_lt _ (by decide)

theorem tadd_lt (u t : Nat) : tadd u t < 4826809 :=
  mk6_lt (ml _) (ml _) (ml _) (ml _) (ml _) (ml _)

theorem tadd_5 (u t : Nat) : tadd u t / 371293 % 13 = (u / 371293 % 13 + t / 371293 % 13) % 13 :=
  mk6_5 (ml _) (ml _) (ml _) (ml _) (ml _) (ml _)
theorem tadd_4 (u t : Nat) : tadd u t / 28561 % 13 = (u / 28561 % 13 + t / 28561 % 13) % 13 :=
  mk6_4 (ml _) (ml _) (ml _) (ml _) (ml _) (ml _)
theorem tadd_3 (u t : Nat) : tadd u t / 2197 % 13 = (u / 2197 % 13 + t / 2197 % 13) % 13 :=
  mk6_3 (ml _) (ml _) (ml _) (ml _) (ml _) (ml _)
theorem tadd_2 (u t : Nat) : tadd u t / 169 % 13 = (u / 169 % 13 + t / 169 % 13) % 13 :=
  mk6_2 (ml _) (ml _) (ml _) (ml _) (ml _) (ml _)
theorem tadd_1 (u t : Nat) : tadd u t / 13 % 13 = (u / 13 % 13 + t / 13 % 13) % 13 :=
  mk6_1 (ml _) (ml _) (ml _) (ml _) (ml _) (ml _)
theorem tadd_0 (u t : Nat) : tadd u t / 1 % 13 = (u / 1 % 13 + t / 1 % 13) % 13 :=
  mk6_0 (ml _) (ml _) (ml _) (ml _) (ml _) (ml _)

/-- Two words with the same six base-13 digits are equal. -/
theorem eq_of_digits {x y : Nat} (hx : x < 4826809) (hy : y < 4826809)
    (h5 : x / 371293 % 13 = y / 371293 % 13) (h4 : x / 28561 % 13 = y / 28561 % 13)
    (h3 : x / 2197 % 13 = y / 2197 % 13) (h2 : x / 169 % 13 = y / 169 % 13)
    (h1 : x / 13 % 13 = y / 13 % 13) (h0 : x / 1 % 13 = y / 1 % 13) : x = y := by
  rw [← recon6 x hx, ← recon6 y hy, h5, h4, h3, h2, h1, h0]

theorem tadd_zero (u : Nat) (hu : u < 4826809) : tadd u 0 = u :=
  eq_of_digits (tadd_lt _ _) hu
    (by simp only [tadd_5]; omega) (by simp only [tadd_4]; omega)
    (by simp only [tadd_3]; omega) (by simp only [tadd_2]; omega)
    (by simp only [tadd_1]; omega) (by simp only [tadd_0]; omega)

/-! ### The syndrome -/

def packS (p q r s : Nat) : Nat := ((p * 13 + q) * 13 + r) * 13 + s

theorem packS_0 {p q r s : Nat} (hp : p < 13) (hq : q < 13) (hr : r < 13) (hs : s < 13) :
    packS p q r s / 2197 % 13 = p := by unfold packS; omega

theorem packS_1 {p q r s : Nat} (_hp : p < 13) (hq : q < 13) (hr : r < 13) (hs : s < 13) :
    packS p q r s / 169 % 13 = q := by unfold packS; omega

theorem packS_2 {p q r s : Nat} (_hp : p < 13) (_hq : q < 13) (hr : r < 13) (hs : s < 13) :
    packS p q r s / 13 % 13 = r := by unfold packS; omega

theorem packS_3 {p q r s : Nat} (_hp : p < 13) (_hq : q < 13) (_hr : r < 13) (hs : s < 13) :
    packS p q r s % 13 = s := by unfold packS; omega

theorem packS_lt {p q r s : Nat} (hp : p < 13) (hq : q < 13) (hr : r < 13) (hs : s < 13) :
    packS p q r s < 28561 := by unfold packS; omega

/-- `sigma(w) = (w1 - 2 w0, w3 - 11 w2, w4, w5 - w0)`, with `-2 = 11`, `-11 = 2`,
`-1 = 12` as nonnegative representatives. -/
def synD (a b c d e f : Nat) : Nat :=
  packS ((b + 11 * a) % 13) ((d + 2 * c) % 13) (e % 13) ((f + 12 * a) % 13)

def syn (u : Nat) : Nat :=
  synD (u / 371293 % 13) (u / 28561 % 13) (u / 2197 % 13) (u / 169 % 13)
    (u / 13 % 13) (u / 1 % 13)

theorem syn_lt (u : Nat) : syn u < 28561 := by
  unfold syn synD
  exact packS_lt (ml _) (ml _) (ml _) (ml _)

/-- componentwise addition of syndrome codes -/
def addSyn (s e : Nat) : Nat :=
  packS ((s / 2197 % 13 + e / 2197 % 13) % 13) ((s / 169 % 13 + e / 169 % 13) % 13)
    ((s / 13 % 13 + e / 13 % 13) % 13) ((s % 13 + e % 13) % 13)

theorem comp0 (a b i j : Nat) :
    ((b + j) % 13 + 11 * ((a + i) % 13)) % 13
      = ((b + 11 * a) % 13 + (j + 11 * i) % 13) % 13 := by omega

theorem comp1 (c d k l : Nat) :
    ((d + l) % 13 + 2 * ((c + k) % 13)) % 13
      = ((d + 2 * c) % 13 + (l + 2 * k) % 13) % 13 := by omega

theorem comp2 (e m : Nat) : ((e + m) % 13) % 13 = (e % 13 + m % 13) % 13 := by omega

theorem comp3 (a f i n : Nat) :
    ((f + n) % 13 + 12 * ((a + i) % 13)) % 13
      = ((f + 12 * a) % 13 + (n + 12 * i) % 13) % 13 := by omega

/-- **The bridge: `sigma` is additive.**  Translating a word by an offset translates
its syndrome by the offset's syndrome. -/
theorem synD_add (a b c d e f i j k l m n : Nat) :
    synD ((a + i) % 13) ((b + j) % 13) ((c + k) % 13) ((d + l) % 13)
        ((e + m) % 13) ((f + n) % 13)
      = addSyn (synD a b c d e f) (synD i j k l m n) := by
  unfold addSyn synD
  rw [packS_0 (by omega) (by omega) (by omega) (by omega),
      packS_1 (by omega) (by omega) (by omega) (by omega),
      packS_2 (by omega) (by omega) (by omega) (by omega),
      packS_3 (by omega) (by omega) (by omega) (by omega),
      packS_0 (by omega) (by omega) (by omega) (by omega),
      packS_1 (by omega) (by omega) (by omega) (by omega),
      packS_2 (by omega) (by omega) (by omega) (by omega),
      packS_3 (by omega) (by omega) (by omega) (by omega)]
  rw [comp0, comp1, comp2, comp3]

/-- **`sigma` intertwines translation with syndrome addition.** -/
theorem syn_tadd (u t : Nat) : syn (tadd u t) = addSyn (syn u) (syn t) := by
  show synD (tadd u t / 371293 % 13) (tadd u t / 28561 % 13) (tadd u t / 2197 % 13)
      (tadd u t / 169 % 13) (tadd u t / 13 % 13) (tadd u t / 1 % 13) = _
  rw [tadd_5 u t, tadd_4 u t, tadd_3 u t, tadd_2 u t, tadd_1 u t, tadd_0 u t]
  exact synD_add _ _ _ _ _ _ _ _ _ _ _ _

/-! ### The fibre coordinates

`enc` and `(syn, kap)` are mutually inverse bijections
`Fin 4826809 <-> [0,28561) x [0,169)`.  Concretely: a syndrome `(p,q,r,t)` and a
`K`-coordinate `k = (w0, w2)` determine the word
`w = (w0, p + 2 w0, w2, q + 11 w2, r, t + w0)`. -/

def enc (s k : Nat) : Nat :=
  mk6 (k / 13 % 13)
      ((s / 2197 % 13 + 2 * (k / 13 % 13)) % 13)
      (k % 13)
      ((s / 169 % 13 + 11 * (k % 13)) % 13)
      (s / 13 % 13)
      ((s % 13 + k / 13 % 13) % 13)

def kap (u : Nat) : Nat := (u / 371293 % 13) * 13 + u / 2197 % 13

theorem enc_lt (s k : Nat) : enc s k < 4826809 :=
  mk6_lt (ml _) (ml _) (ml _) (ml _) (ml _) (ml _)

theorem kap_lt (u : Nat) : kap u < 169 := by
  have h1 : u / 371293 % 13 < 13 := ml _
  have h2 : u / 2197 % 13 < 13 := ml _
  unfold kap; omega

theorem syn_enc {s : Nat} (hs : s < 28561) (k : Nat) : syn (enc s k) = s := by
  show synD (enc s k / 371293 % 13) (enc s k / 28561 % 13) (enc s k / 2197 % 13)
      (enc s k / 169 % 13) (enc s k / 13 % 13) (enc s k / 1 % 13) = s
  unfold enc
  rw [mk6_5 (ml _) (ml _) (ml _) (ml _) (ml _) (ml _),
      mk6_4 (ml _) (ml _) (ml _) (ml _) (ml _) (ml _),
      mk6_3 (ml _) (ml _) (ml _) (ml _) (ml _) (ml _),
      mk6_2 (ml _) (ml _) (ml _) (ml _) (ml _) (ml _),
      mk6_1 (ml _) (ml _) (ml _) (ml _) (ml _) (ml _),
      mk6_0 (ml _) (ml _) (ml _) (ml _) (ml _) (ml _)]
  unfold synD
  have s0 : ∀ x w : Nat, ((x % 13 + 2 * w) % 13 + 11 * w) % 13 = x % 13 := by
    intro x w; omega
  have s1 : ∀ x w : Nat, ((x % 13 + 11 * w) % 13 + 2 * w) % 13 = x % 13 := by
    intro x w; omega
  have s2 : ∀ x : Nat, (x % 13) % 13 = x % 13 := by intro x; omega
  have s3 : ∀ x w : Nat, ((x % 13 + w) % 13 + 12 * w) % 13 = x % 13 := by
    intro x w; omega
  rw [s0, s1, s2, s3]
  unfold packS; omega

theorem kap_enc (s : Nat) {k : Nat} (hk : k < 169) : kap (enc s k) = k := by
  show (enc s k / 371293 % 13) * 13 + enc s k / 2197 % 13 = k
  unfold enc
  rw [mk6_5 (ml _) (ml _) (ml _) (ml _) (ml _) (ml _),
      mk6_3 (ml _) (ml _) (ml _) (ml _) (ml _) (ml _)]
  omega

theorem enc_syn_kap {u : Nat} (hu : u < 4826809) : enc (syn u) (kap u) = u := by
  have hk5 : kap u / 13 % 13 = u / 371293 % 13 := by
    have h2 : u / 2197 % 13 < 13 := ml _
    have h1 : u / 371293 % 13 < 13 := ml _
    unfold kap; omega
  have hk3 : kap u % 13 = u / 2197 % 13 := by
    have h2 : u / 2197 % 13 < 13 := ml _
    unfold kap; omega
  have hs0 : syn u / 2197 % 13 = (u / 28561 % 13 + 11 * (u / 371293 % 13)) % 13 :=
    packS_0 (ml _) (ml _) (ml _) (ml _)
  have hs1 : syn u / 169 % 13 = (u / 169 % 13 + 2 * (u / 2197 % 13)) % 13 :=
    packS_1 (ml _) (ml _) (ml _) (ml _)
  have hs2 : syn u / 13 % 13 = u / 13 % 13 % 13 :=
    packS_2 (ml _) (ml _) (ml _) (ml _)
  have hs3 : syn u % 13 = (u / 1 % 13 + 12 * (u / 371293 % 13)) % 13 :=
    packS_3 (ml _) (ml _) (ml _) (ml _)
  have g0 : ∀ x w : Nat, ((x % 13 + 11 * w) % 13 + 2 * w) % 13 = x % 13 := by
    intro x w; omega
  have g1 : ∀ x w : Nat, ((x % 13 + 2 * w) % 13 + 11 * w) % 13 = x % 13 := by
    intro x w; omega
  have g2 : ∀ x : Nat, x % 13 % 13 = x % 13 := by intro x; omega
  have g3 : ∀ x w : Nat, ((x % 13 + 12 * w) % 13 + w) % 13 = x % 13 := by
    intro x w; omega
  show mk6 _ _ _ _ _ _ = u
  rw [hk5, hk3, hs0, hs1, hs2, hs3, g0, g1, g2, g3]
  exact recon6 u hu

/-! ### The offsets

`offWords` is `{-1,0,1}^6` as 729 words; `nb u` is the closed cyclic neighbourhood of `u`,
obtained by translating `u` by each offset. -/

def offWords : List Nat :=
  ds.flatMap fun i => ds.flatMap fun j => ds.flatMap fun k => ds.flatMap fun l =>
    ds.flatMap fun m => ds.map fun n => mk6 i j k l m n

def nb (u : Nat) : List Nat := offWords.map (tadd u)

private lemma pick {a b : Nat} (ha : a < 13) (hb : b < 13) (h : sconf a b = true) :
    ∃ i ∈ ds, b = (a + i) % 13 := by
  obtain ⟨i, hi, he⟩ := List.any_eq_true.mp (sconf_cases a ha b hb h)
  exact ⟨i, hi, by simpa using he⟩

private lemma memOffW {i j k l m n : Nat} (hi : i ∈ ds) (hj : j ∈ ds) (hk : k ∈ ds)
    (hl : l ∈ ds) (hm : m ∈ ds) (hn : n ∈ ds) : mk6 i j k l m n ∈ offWords := by
  refine List.mem_flatMap.mpr ⟨i, hi, ?_⟩
  refine List.mem_flatMap.mpr ⟨j, hj, ?_⟩
  refine List.mem_flatMap.mpr ⟨k, hk, ?_⟩
  refine List.mem_flatMap.mpr ⟨l, hl, ?_⟩
  refine List.mem_flatMap.mpr ⟨m, hm, ?_⟩
  exact List.mem_map.mpr ⟨n, hn, rfl⟩

private lemma ds_lt {i : Nat} (hi : i ∈ ds) : i < 13 := by
  have h : i = 12 ∨ i = 0 ∨ i = 1 := by simpa [ds] using hi
  omega

/-- **Conflict means "is a translate by an offset".** -/
theorem mem_nb (u v : Nat) (hv : v < 4826809) (h : wconfN u v = true) : v ∈ nb u := by
  simp only [wconfN, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  obtain ⟨n, hn, e0⟩ := pick (ml _) (ml _) h0
  obtain ⟨m, hm, e1⟩ := pick (ml _) (ml _) h1
  obtain ⟨l, hl, e2⟩ := pick (ml _) (ml _) h2
  obtain ⟨k, hk, e3⟩ := pick (ml _) (ml _) h3
  obtain ⟨j, hj, e4⟩ := pick (ml _) (ml _) h4
  obtain ⟨i, hi, e5⟩ := pick (ml _) (ml _) h5
  refine List.mem_map.mpr ⟨mk6 i j k l m n, memOffW hi hj hk hl hm hn, ?_⟩
  show mk6 _ _ _ _ _ _ = v
  rw [mk6_5 (ds_lt hi) (ds_lt hj) (ds_lt hk) (ds_lt hl) (ds_lt hm) (ds_lt hn),
      mk6_4 (ds_lt hi) (ds_lt hj) (ds_lt hk) (ds_lt hl) (ds_lt hm) (ds_lt hn),
      mk6_3 (ds_lt hi) (ds_lt hj) (ds_lt hk) (ds_lt hl) (ds_lt hm) (ds_lt hn),
      mk6_2 (ds_lt hi) (ds_lt hj) (ds_lt hk) (ds_lt hl) (ds_lt hm) (ds_lt hn),
      mk6_1 (ds_lt hi) (ds_lt hj) (ds_lt hk) (ds_lt hl) (ds_lt hm) (ds_lt hn),
      mk6_0 (ds_lt hi) (ds_lt hj) (ds_lt hk) (ds_lt hl) (ds_lt hm) (ds_lt hn)]
  rw [← e5, ← e4, ← e3, ← e2, ← e1, ← e0]
  exact recon6 v hv

/-! ### Raw `Nat` data lifted to `Code` -/

def toCode (u : Nat) : Code := ⟨u % 4826809, Nat.mod_lt _ (by decide)⟩

theorem toCode_val {u : Nat} (h : u < 4826809) : (toCode u).val = u := Nat.mod_eq_of_lt h

theorem toCode_self (u : Code) : toCode u.val = u := Fin.ext (toCode_val u.isLt)

end BaseC13
end ShannonBounds
