import Mathlib
import Kourovka1490.SpectralJacobi

/-!
# Removing the complex coefficient assumption

The coefficients generate a countable subfield. We embed a transcendence
basis of that subfield into one of the complex numbers and extend the
embedding over the algebraic extension.
-/

namespace Kourovka1490.Spectral
open Cardinal

theorem countable_embedding (K : Type*) [Field K] [CharZero K] [Countable K] :
    Nonempty (K →+* ℂ) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hC : ℵ₀ < #ℂ := by rw [mk_complex]; exact aleph0_lt_continuum
  have : Infinite t := by
    apply aleph0_le_mk_iff.mp
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      _ ht mk_le_aleph0 hC]
    exact hC.le
  obtain ⟨u, hu⟩ := Countable.exists_injective_nat s
  let e : s → t := (Infinite.natEmbedding t) ∘ u
  have he : Function.Injective e := (Infinite.natEmbedding t).injective.comp hu
  let A := Algebra.adjoin ℚ (Set.range (Subtype.val : s → K))
  let B := Algebra.adjoin ℚ (Set.range ((Subtype.val : t → ℂ) ∘ e))
  let f : A ≃ₐ[ℚ] B := hs.1.aevalEquiv.symm.trans (ht.1.comp e he).aevalEquiv
  let F : A →+* ℂ := B.val.toRingHom.comp f.toRingHom
  have hF : Function.Injective F := Subtype.val_injective.comp f.injective
  let _ : Algebra A ℂ := F.toAlgebra
  have : Module.IsTorsionFree A ℂ := Module.isTorsionFree_iff_algebraMap_injective.mpr hF
  have : Algebra.IsAlgebraic A K := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift : K →ₐ[A] ℂ).toRingHom⟩

/-- The spectral obstruction, with no countability or cardinality condition
on the field in which the commutator array takes its values. -/
theorem two_derivations {K : Type*} [Field K] [CharZero K] {c : ℕ → ℕ → K} {k D : ℕ}
    (hk : 2 ≤ k)
    (h : ∀ i j, c i j = c (i+1) j + c i (j+1))
    (hh : ∀ i j, c i j = c (i+k) j + c i (j+k))
    (ha : ∀ i j, c j i = -c i j)
    (hj : ∀ i j r, c i j * c (i+j+D) r + c j r * c (j+r+D) i + c r i * c (r+i+D) j = 0)
    (hp : ∀ n : ℕ, ∃ i j, c (i+n) (j+n) ≠ 0) : False := by
  let s := Set.range (fun ij : ℕ × ℕ => c ij.1 ij.2)
  let L := Subfield.closure s
  have hs : s.Countable := Set.countable_range _
  have : Countable L := mk_le_aleph0_iff.mp
    ((Subfield.cardinalMk_closure_le_max s).trans (max_le hs.le_aleph0 le_rfl))
  obtain ⟨e⟩ := countable_embedding L
  let d : ℕ → ℕ → L := fun i j => ⟨c i j, Subfield.subset_closure ⟨(i,j), rfl⟩⟩
  refine spectral_contradiction (c := fun i j => e (d i j)) (D := D) hk ?_ ?_ ?_ ?_ ?_
  · intro i j
    rw [← map_add]
    exact congrArg e (Subtype.ext (h i j))
  · intro i j
    rw [← map_add]
    exact congrArg e (Subtype.ext (hh i j))
  · intro i j
    rw [← map_neg]
    exact congrArg e (Subtype.ext (ha i j))
  · intro i j r
    rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, ← map_zero e]
    exact congrArg e (Subtype.ext (hj i j r))
  · intro n
    obtain ⟨i, j, hn⟩ := hp n
    refine ⟨i, j, ?_⟩
    rw [← map_zero e, Ne, e.injective.eq_iff]
    exact fun he => hn (congrArg Subtype.val he)

end Kourovka1490.Spectral
