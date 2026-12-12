import K2047.Base

open Set Topology
namespace K2047

/-- The usual measurable space on a sum of Borel spaces is the Borel space
of the disjoint union topology. -/
local instance sumBorel {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [MeasurableSpace α] [MeasurableSpace β] [BorelSpace α] [BorelSpace β] :
    BorelSpace (α ⊕ β) where
  measurable_eq := by
    refine le_antisymm ?_ ?_
    · intro s hs
      obtain ⟨hl, hr⟩ := measurableSet_sum_iff.mp hs
      let _ : MeasurableSpace (α ⊕ β) := borel (α ⊕ β)
      let _ : BorelSpace (α ⊕ β) := ⟨rfl⟩
      exact MeasurableSet.of_union_range_cover IsOpenEmbedding.inl.measurableEmbedding
        IsOpenEmbedding.inr.measurableEmbedding (by rw [range_inl_union_range_inr]) hl hr
    · refine MeasurableSpace.generateFrom_le fun s hs => ?_
      obtain ⟨hl, hr⟩ := isOpen_sum_iff.mp hs
      exact measurableSet_sum_iff.mpr ⟨hl.measurableSet, hr.measurableSet⟩

/-- All probabilities on `X` use the Borel σ-algebra of its compact topology. -/
instance borelX : BorelSpace X := sumBorel (α := Line) (β := Bits)

end K2047

