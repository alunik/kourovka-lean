import K55.UnipotentFiltration
import K55.LaurentDiff

/-! Descent of the filtration to arbitrary fields and to finitely generated abelian groups. -/

noncomputable section
open scoped TensorProduct
open Additive (ofMul)

namespace K55.Unipotent

def extend {R : Type*} [CommRing R] (K : Type*) [Field K] [Algebra R K]
    {M : Type*} [AddCommGroup M] [Module R M] (ρ : Γ →* (M ≃ₗ[R] M)) :
    Γ →* ((K ⊗[R] M) ≃ₗ[K] (K ⊗[R] M)) where
  toFun g := (ρ g).baseChange R K M M
  map_one' := by rw [map_one, LinearEquiv.baseChange_one]
  map_mul' g h := by rw [map_mul, LinearEquiv.baseChange_mul]

section Field

variable {K L E : Type*} [Field K] [Field L] [Algebra K L] [AddCommGroup E] [Module K E]
  (ρ : Γ →* (E ≃ₗ[K] E))

lemma piece_of_extend (m d : ℕ) (x : E)
    (hx : (1:L) ⊗ₜ[K] x ∈ piece (extend L ρ) m d) : x ∈ piece ρ m d := by
  induction d generalizing x with
  | zero =>
    rw [piece_zero, Submodule.mem_bot] at hx ⊢
    simpa using hx
  | succ d ih =>
    rw [mem_piece_succ] at hx ⊢
    intro h
    apply ih
    rw [TensorProduct.tmul_sub]
    exact hx h

/-- A common filtration over the original field, in particular over ℚ. -/
theorem virtual_unipotence [FiniteDimensional K E] :
    ∃ m d : ℕ, 0 < m ∧ piece ρ m d = ⊤ := by
  obtain ⟨m,d,hm,h⟩ := exists_filtration (extend (AlgebraicClosure K) ρ)
  refine ⟨m,d,hm,top_unique ?_⟩
  intro x _
  apply piece_of_extend (L := AlgebraicClosure K) ρ m d x
  rw [h]
  exact Submodule.mem_top

end Field

section Lattice

variable {U : Type*} [CommGroup U] (ρ : Γ →* MulAut U)

def integralAction : Γ →* (Additive U ≃ₗ[ℤ] Additive U) where
  toFun g := (MulEquiv.toAdditive (ρ g)).toIntLinearEquiv
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

lemma torsion_of_rational_zero (u : U)
    (h : (1:ℚ) ⊗ₜ[ℤ] ofMul u = 0) : IsOfFinOrder u := by
  let f := TensorProduct.mk ℤ ℚ (Additive U) 1
  obtain ⟨s,hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) f).mp
    (show f (ofMul u) = 0 from h)
  refine isOfFinOrder_iff_zpow_eq_one.mpr ⟨s.val, nonZeroDivisors.ne_zero s.property, ?_⟩
  exact congrArg Additive.toMul hs

lemma diff_of_piece (m d : ℕ) (u : U)
    (hu : (1:ℚ) ⊗ₜ[ℤ] ofMul u ∈ piece (extend ℚ (integralAction ρ)) m d) :
    Laurent.diff (fun h : H => ρ (Γ.ι (h^m))) IsOfFinOrder d u := by
  induction d generalizing u with
  | zero =>
    rw [piece_zero, Submodule.mem_bot] at hu
    exact torsion_of_rational_zero u hu
  | succ d ih =>
    intro h
    apply ih
    rw [ofMul_div, TensorProduct.tmul_sub]
    exact (mem_piece_succ _ _ _ _).mp hu h

/-- A single power and a single depth suffice for every element of the lattice.
The bottom term is the torsion subgroup. -/
theorem virtual_unipotence_fg [Group.FG U] :
    ∃ m d : ℕ, 0 < m ∧ ∀ u : U,
      Laurent.diff (fun h : H => ρ (Γ.ι (h^m))) IsOfFinOrder d u := by
  have : Module.Finite ℤ (Additive U) :=
    Module.Finite.iff_addGroup_fg.mpr (GroupFG.iff_add_fg.mp inferInstance)
  obtain ⟨m,d,hm,h⟩ := virtual_unipotence (extend ℚ (integralAction ρ))
  refine ⟨m,d,hm,fun u => diff_of_piece ρ m d u ?_⟩
  rw [h]
  exact Submodule.mem_top

end Lattice
end K55.Unipotent
