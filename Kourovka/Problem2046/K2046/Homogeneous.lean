import Mathlib

/-! # A homogeneous space from a compact set of orbit representatives -/

noncomputable section
open Set

namespace K2046

/-- When a compact set takes x to every point, the canonical map from
the quotient by its stabilizer is an equivariant homeomorphism. -/
theorem homogeneous_of_compact_transitive {G X : Type} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
    {x : X} {C : Set G} (hC : IsCompact C) (ht : ∀ y : X, ∃ g ∈ C, g • x = y) :
    ∃ H : Subgroup G, IsClosed (H : Set G) ∧
      ∃ e : (G ⧸ H) ≃ₜ X, ∀ (g : G) (q : G ⧸ H), e (g • q) = g • e q := by
  let H := MulAction.stabilizer G x
  have ho : Continuous (fun g : G => g • x) := continuous_id.smul continuous_const
  have hH : IsClosed (H : Set G) := isClosed_eq ho continuous_const
  let f : G ⧸ H → X := MulAction.ofQuotientStabilizer G x
  have hi : Function.Injective f := MulAction.injective_ofQuotientStabilizer G x
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨g, _, hg⟩ := ht y
    exact ⟨QuotientGroup.mk g, hg⟩
  have him : (QuotientGroup.mk : G → G ⧸ H) '' C = univ := by
    apply eq_univ_of_forall
    intro q
    obtain ⟨g, hg, he⟩ := ht (f q)
    exact ⟨g, hg, hi he⟩
  have : CompactSpace (G ⧸ H) := by
    apply isCompact_univ_iff.mp
    rw [← him]
    exact hC.image QuotientGroup.continuous_mk
  let e : (G ⧸ H) ≃ X := Equiv.ofBijective f ⟨hi, hs⟩
  have he : Continuous e := (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr ho
  exact ⟨H, hH, he.homeoOfEquivCompactToT2, MulAction.ofQuotientStabilizer_smul G x⟩

end K2046
