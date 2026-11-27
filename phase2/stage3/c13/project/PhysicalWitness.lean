import C13Fibres

namespace OddCycle.Certificate
open ShannonBounds.BaseC13

/-- The encoded IDs in one fibre, in the physical (w0,w2) order. -/
structure PhysicalFibre where
  syndrome : Nat
  ids : List Nat
  exactIDs : ids = (List.range 169).map (enc syndrome)

/-- The explicit JSON vertex lists, grouped by fibre, describe exactly the
    physical finite set used by the C13 block constructor. -/
theorem mem_pre_ids (fs : List PhysicalFibre) (row : List Nat)
    (hrow : fs.map PhysicalFibre.syndrome = row) (u : Code) :
    u ∈ Pre row ↔ u.val ∈ fs.flatMap PhysicalFibre.ids := by
  subst row
  constructor
  · intro h
    obtain ⟨s, hs, hu⟩ := Finset.mem_biUnion.mp h
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    obtain ⟨k, hk, hku⟩ := Finset.mem_image.mp hu
    apply List.mem_flatMap.mpr
    refine ⟨f, hf, ?_⟩
    rw [f.exactIDs]
    apply List.mem_map.mpr
    refine ⟨k, List.mem_range.mpr (Finset.mem_range.mp hk), ?_⟩
    exact (toCode_val (enc_lt _ _)).symm.trans (congrArg Fin.val hku)
  · intro h
    obtain ⟨f, hf, hu⟩ := List.mem_flatMap.mp h
    rw [f.exactIDs] at hu
    obtain ⟨k, hk, hku⟩ := List.mem_map.mp hu
    apply Finset.mem_biUnion.mpr
    refine ⟨f.syndrome, List.mem_toFinset.mpr (List.mem_map.mpr ⟨f, hf, rfl⟩), ?_⟩
    apply Finset.mem_image.mpr
    exact ⟨k, Finset.mem_range.mpr (List.mem_range.mp hk),
      Fin.ext ((toCode_val (enc_lt _ _)).trans hku)⟩

end OddCycle.Certificate
