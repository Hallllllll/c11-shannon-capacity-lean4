import Schedule

set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

namespace OddCycle.Certificate

def incumbent : ℕ := 2297150827901959747139737451826412463524068876698866345968814378165616372386541116569482134904483532160166310139786473300562482906233610661186344482083181715926128195302986018093669945573578370198333525156793471991846130810121278039943684670087094139774504143850236629521169157440185926597427016670256552538902104396059442996340329661880492647484126073749332084600539451180631385261451705570295317582017651093392064512
def incumbentDimension : ℕ := 522
def num : ℕ := 6302931318599290
def den : ℕ := 1000000000000000
noncomputable def lower : ℝ := (num : ℝ) / den

theorem integer_comparison :
    incumbent * den ^ incumbentDimension < num ^ incumbentDimension ∧
      num ^ 522 < M * den ^ 522 := by decide

theorem exists_code : ∃ s, (Power 13 522).IsNIndepSet 2297333383004647530881604587489162458600709285437080518240723249419835120908261789711339323202753571237913356054728017521926704476423073098722693727945950681544374526464004088698004199854080167495523231884420178286511454217609784437168333776189780752396884476925673758438959101904070209126090700828221485543477360075809511227717230113319727810593374325536510626223325030077170178699870699565395509916121002917612224512 s := by
  obtain ⟨s, hs⟩ := (Power 13 522).exists_isNIndepSet_indepNum
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (s := s)
    (show M ≤ s.card from hs.card_eq.symm ▸ independence)
  exact ⟨t, ⟨hs.isIndepSet.mono (by simpa using hts), ht⟩⟩

theorem root_bound : (M : ℝ) ^ (1 / (522 : ℝ)) ≤ theta 13 :=
  capacity_of_card (by decide : 0 < 522) independence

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
    (2297150827901959747139737451826412463524068876698866345968814378165616372386541116569482134904483532160166310139786473300562482906233610661186344482083181715926128195302986018093669945573578370198333525156793471991846130810121278039943684670087094139774504143850236629521169157440185926597427016670256552538902104396059442996340329661880492647484126073749332084600539451180631385261451705570295317582017651093392064512 : ℝ) ^ (1 / (522 : ℝ)) < (6302931318599290 : ℝ) / 1000000000000000 ∧
    (6302931318599290 : ℝ) / 1000000000000000 < (2297333383004647530881604587489162458600709285437080518240723249419835120908261789711339323202753571237913356054728017521926704476423073098722693727945950681544374526464004088698004199854080167495523231884420178286511454217609784437168333776189780752396884476925673758438959101904070209126090700828221485543477360075809511227717230113319727810593374325536510626223325030077170178699870699565395509916121002917612224512 : ℝ) ^ (1 / (522 : ℝ)) ∧
    (2297333383004647530881604587489162458600709285437080518240723249419835120908261789711339323202753571237913356054728017521926704476423073098722693727945950681544374526464004088698004199854080167495523231884420178286511454217609784437168333776189780752396884476925673758438959101904070209126090700828221485543477360075809511227717230113319727810593374325536510626223325030077170178699870699565395509916121002917612224512 : ℝ) ^ (1 / (522 : ℝ)) ≤ theta 13 := by
  exact ⟨root_lt_ratio (by decide : 0 < den) (by decide : 0 < incumbentDimension)
      integer_comparison.1,
    ratio_lt_root (by decide : 0 < den) (by decide : 0 < 522) integer_comparison.2,
    root_bound⟩

end OddCycle.Certificate

#print axioms OddCycle.Certificate.exists_code
#print axioms OddCycle.Certificate.independence
#print axioms OddCycle.Certificate.comparison_bound

#print axioms OddCycle.Certificate.integer_comparison
#print axioms OddCycle.Certificate.root_bound
#print axioms OddCycle.Certificate.Base0.baseBlock
#print axioms OddCycle.Certificate.Base0.block_membership
#print axioms OddCycle.Certificate.Base1.baseBlock
#print axioms OddCycle.Certificate.Base1.block_membership
