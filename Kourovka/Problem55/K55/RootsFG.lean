import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.RingTheory.Localization.Submodule

/-!
An intermediate field of a finitely generated extension is finitely generated.
We use the diagonal ideal in the tensor square and faithfully flat descent.
-/

namespace K55

open scoped TensorProduct
open IntermediateField

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

private theorem diagonal_eq_zero_iff (L : IntermediateField k E) (x : E) :
    Algebra.TensorProduct.includeLeftSubRight L E x = 0 ↔ x ∈ L := by
  rw [Algebra.IsEffective.of_faithfullyFlat L E x]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

/-- Finite generation descends to every intermediate field. -/
theorem essFiniteType_intermediateField [Algebra.EssFiniteType k E]
    (L : IntermediateField k E) : Algebra.EssFiniteType k L := by
  classical
  let δ := Algebra.TensorProduct.includeLeftSubRight k E
  let : IsNoetherianRing (E ⊗[k] E) :=
    Algebra.EssFiniteType.isNoetherianRing E (E ⊗[k] E)
  obtain ⟨s, hs, he⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (R := E ⊗[k] E)
      (δ '' (L : Set E))).mp (IsNoetherian.noetherian _)
  obtain ⟨t, ht, hfin, him⟩ := s.finite_toSet.exists_subset_finite_image_eq hs
  let M := adjoin k t
  have hle : L ≤ M := by
    let f := Algebra.TensorProduct.mapOfCompatibleSMul M k E E E
    have hf (y : E) : f (δ y) = Algebra.TensorProduct.includeLeftSubRight M E y := by
      simp only [δ, f, Algebra.TensorProduct.includeLeftSubRight_apply, map_sub,
        Algebra.TensorProduct.mapOfCompatibleSMul_tmul]
    have hi : Ideal.span (δ '' (L : Set E)) ≤ RingHom.ker f := by
      rw [show Ideal.span (δ '' (L : Set E)) = Ideal.span (δ '' t) by rw [him]; exact he]
      apply Ideal.span_le.mpr
      rintro _ ⟨y, hy, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, hf, diagonal_eq_zero_iff]
      exact subset_adjoin k t hy
    intro x hx
    rw [← diagonal_eq_zero_iff, ← hf]
    exact hi (Ideal.subset_span (Set.mem_image_of_mem δ hx))
  have hML : M = L := le_antisymm (adjoin_le_iff.mpr ht) hle
  exact essFiniteType_iff.mpr (hML ▸ fg_adjoin_of_finite hfin)

/-- The relative algebraic closure is a finite extension of the base. -/
theorem finite_algebraicClosure (k E : Type*) [Field k] [Field E] [Algebra k E]
    [Algebra.EssFiniteType k E] : Module.Finite k (algebraicClosure k E) := by
  let := essFiniteType_intermediateField (algebraicClosure k E)
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

end K55
