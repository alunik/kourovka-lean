import K2046.Boundary

/-! # Kourovka Notebook, Problem 20.46 (a) and (b), A. Le Boudec
A homogeneous example answers both questions. The capitalized predicates are
defined in Lattice, Means and Ambient. No hypothesis about a witness is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace K2046
open TopologicalSpace

theorem kourovka_20_46 :
    ∃ (T : Type) (_ : Group T) (_ : TopologicalSpace T)
      (Z : Type) (_ : TopologicalSpace Z) (_ : MulAction T Z)
      (_ : ContinuousSMul T Z) (Δ₁ Δ₂ : Subgroup T),
      IsTopologicalGroup T ∧ T2Space T ∧ LocallyCompactSpace T ∧
      SecondCountableTopology T ∧ CompactSpace Z ∧ T2Space Z ∧ Nonempty Z ∧
      UniversalBoundary T Z ∧
      (∃ P : Subgroup T, IsClosed (P : Set T) ∧
        ∃ e : (T ⧸ P) ≃ₜ Z, ∀ (g : T) (q : T ⧸ P), e (g • q) = g • e q) ∧
      IsUniformLattice Δ₁ ∧ IsUniformLattice Δ₂ ∧
      FaithfulOn Z Δ₁ ∧ FaithfulOn Z Δ₂ ∧
      TopFree Z Δ₁ ∧ ¬ TopFree Z Δ₂ :=
  ⟨G, inferInstance, inferInstance, X, inferInstance, inferInstance, inferInstance,
   Γ₁, Γ₂, inferInstance, inferInstance, inferInstance, inferInstance,
   inferInstance, inferInstance, inferInstance, universal, homogeneous,
   exact₁.isUniformLattice, exact₂.isUniformLattice, first_faithful, second_faithful,
   first_free, second_not_free⟩

#print axioms kourovka_20_46
end K2046
