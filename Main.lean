import Schedule

/-! The 213-coordinate eleven-cycle certificate and its exact record comparison. -/

namespace OddCycle.Certificate

/-- Cardinality of Protti's September 2026 R10 construction in the same dimension. -/
def incumbent : ℕ :=
  15582586090557143524934051605443136904729933830494234387625652511238161574916839372123149750083049477381054551299577047578167518160385837117810087560279395

def num : ℕ := 5295526035422003
def den : ℕ := 1000000000000000
noncomputable def lower : ℝ := (num : ℝ) / den

/-- The complete strict comparison, expressed solely with natural numbers. -/
theorem integer_comparison :
    incumbent * den ^ 213 < num ^ 213 ∧ num ^ 213 < M * den ^ 213 := by decide

theorem exists_code : ∃ s, (Power 11 213).IsNIndepSet M s := by
  obtain ⟨s, hs⟩ := (Power 11 213).exists_isNIndepSet_indepNum
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (s := s)
    (show M ≤ s.card from hs.card_eq.symm ▸ independence)
  exact ⟨t, ⟨hs.isIndepSet.mono (by simpa using hts), ht⟩⟩

theorem root_bound : (M : ℝ) ^ (1 / (213 : ℝ)) ≤ theta 11 :=
  capacity_of_card (by decide : 0 < 213) independence

private theorem interpolate {a b u v k : ℕ} (hb : 0 < b) (hk : 0 < k)
    (left : u * b ^ k < a ^ k) (right : a ^ k ≤ v * b ^ k) :
    (u : ℝ) ^ (1 / (k : ℝ)) < (a : ℝ) / b ∧
      (a : ℝ) / b ≤ (v : ℝ) ^ (1 / (k : ℝ)) := by
  have hpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  constructor
  · rw [one_div, Real.rpow_inv_lt_iff_of_pos (by positivity) (by positivity) hkpos,
      Real.rpow_natCast, div_pow, lt_div_iff₀ (pow_pos hpos _)]
    exact_mod_cast left
  · rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) hkpos,
      Real.rpow_natCast, div_pow, div_le_iff₀ (pow_pos hpos _)]
    exact_mod_cast right

/-- The rational strictly exceeds the previous exact root and lower-bounds capacity. -/
theorem record_bound :
    (incumbent : ℝ) ^ (1 / (213 : ℝ)) < lower ∧ lower ≤ theta 11 := by
  have h := interpolate (by decide : 0 < den) (by decide : 0 < 213)
    integer_comparison.1 integer_comparison.2.le
  exact ⟨h.1, h.2.trans root_bound⟩

end OddCycle.Certificate

#print axioms OddCycle.Certificate.exists_code
#print axioms OddCycle.Certificate.independence
#print axioms OddCycle.Certificate.record_bound
