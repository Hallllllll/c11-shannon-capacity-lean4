import Schedule

namespace OddCycle.Certificate

def incumbent : ℕ := 15591134491914401709869627317363574863375117262632984554863890710020185846438482471860434345982004244032787459255535682971554522191789261830834357860345096
def incumbentDimension : ℕ := 213
def num : ℕ := 5295539743955258
def den : ℕ := 1000000000000000
noncomputable def lower : ℝ := (num : ℝ) / den

theorem integer_comparison :
    incumbent * den ^ incumbentDimension < num ^ incumbentDimension ∧
      num ^ 213 < M * den ^ 213 := by decide

theorem exists_code : ∃ s, (Power 11 213).IsNIndepSet 15591194246977457486822150367534232276123952047749162389551550971606709971094077052406055780121893311214858780147418242315382686838337835603453486452667408 s := by
  obtain ⟨s, hs⟩ := (Power 11 213).exists_isNIndepSet_indepNum
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (s := s)
    (show M ≤ s.card from hs.card_eq.symm ▸ independence)
  exact ⟨t, ⟨hs.isIndepSet.mono (by simpa using hts), ht⟩⟩

theorem root_bound : (M : ℝ) ^ (1 / (213 : ℝ)) ≤ theta 11 :=
  capacity_of_card (by decide : 0 < 213) independence

private theorem root_lt_ratio {u a b k : ℕ} (hb : 0 < b) (hk : 0 < k)
    (h : u * b ^ k < a ^ k) :
    (u : ℝ) ^ (1 / (k : ℝ)) < (a : ℝ) / b := by
  have hpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [one_div, Real.rpow_inv_lt_iff_of_pos (by positivity) (by positivity) hkpos,
    Real.rpow_natCast, div_pow, lt_div_iff₀ (pow_pos hpos _)]
  exact_mod_cast h

private theorem ratio_lt_root {v a b k : ℕ} (hb : 0 < b) (hk : 0 < k)
    (h : a ^ k < v * b ^ k) :
    (a : ℝ) / b < (v : ℝ) ^ (1 / (k : ℝ)) := by
  have hpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [one_div, Real.lt_rpow_inv_iff_of_pos (by positivity) (by positivity) hkpos,
    Real.rpow_natCast, div_pow, div_lt_iff₀ (pow_pos hpos _)]
  exact_mod_cast h

private theorem ratio_eq_root {v a b k : ℕ} (hb : 0 < b) (hk : 0 < k)
    (h : a ^ k = v * b ^ k) :
    (a : ℝ) / b = (v : ℝ) ^ (1 / (k : ℝ)) := by
  have hpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  apply le_antisymm
  · rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) hkpos,
      Real.rpow_natCast, div_pow, div_le_iff₀ (pow_pos hpos _)]
    exact_mod_cast h.le
  · rw [one_div, Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) hkpos,
      Real.rpow_natCast, div_pow, le_div_iff₀ (pow_pos hpos _)]
    exact_mod_cast h.ge

/-- The strict gain over the incumbent and the bound on capacity with literal endpoints. -/
theorem comparison_bound :
    (15591134491914401709869627317363574863375117262632984554863890710020185846438482471860434345982004244032787459255535682971554522191789261830834357860345096 : ℝ) ^ (1 / (213 : ℝ)) < (5295539743955258 : ℝ) / 1000000000000000 ∧
    (5295539743955258 : ℝ) / 1000000000000000 < (15591194246977457486822150367534232276123952047749162389551550971606709971094077052406055780121893311214858780147418242315382686838337835603453486452667408 : ℝ) ^ (1 / (213 : ℝ)) ∧
    (15591194246977457486822150367534232276123952047749162389551550971606709971094077052406055780121893311214858780147418242315382686838337835603453486452667408 : ℝ) ^ (1 / (213 : ℝ)) ≤ theta 11 := by
  exact ⟨root_lt_ratio (by decide : 0 < den) (by decide : 0 < incumbentDimension)
      integer_comparison.1,
    ratio_lt_root (by decide : 0 < den) (by decide : 0 < 213) integer_comparison.2,
    root_bound⟩

end OddCycle.Certificate

#print axioms OddCycle.Certificate.exists_code
#print axioms OddCycle.Certificate.independence
#print axioms OddCycle.Certificate.comparison_bound
