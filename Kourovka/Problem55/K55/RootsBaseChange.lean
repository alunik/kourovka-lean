import K55.RootsTorsion
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Algebra.Ring.Aut

/-!
Rationalization preserves each infinite-order element whose difference from one
is nilpotent. The construction is functorial for arbitrary ring automorphisms.
-/

namespace K55

open scoped TensorProduct
noncomputable section

variable {C : Type*} [CommRing C]

/-- The canonical homomorphism from an integer algebra to its rationalization. -/
def rationalMap (C : Type*) [CommRing C] : C →+* ℚ ⊗[ℤ] C :=
  Algebra.TensorProduct.includeRight.toRingHom

theorem rationalMap_apply (x : C) : rationalMap C x = (1 : ℚ) ⊗ₜ[ℤ] x := rfl

/-- Only additive torsion is killed by the canonical map. -/
theorem exists_nsmul_eq_zero_of_rationalMap_eq_zero {x : C} (h : rationalMap C x = 0) :
    ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  change TensorProduct.mk ℤ ℚ C 1 x = 0 at h
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ C 1)).mp h
  have hn : s.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.property
  exact ⟨s.val.natAbs, Int.natAbs_pos.mpr hn, natAbs_nsmul_eq_zero.mpr hs⟩

/-- A non-torsion unipotent unit stays nontrivial under rationalization. -/
theorem rationalMap_ne_one {x : C} (hx : IsNilpotent (x - 1))
    (hinf : ¬ IsOfFinOrder x) : rationalMap C x ≠ 1 := by
  intro h
  have hz : rationalMap C (x - 1) = 0 := by rw [map_sub, h, map_one, sub_self]
  obtain ⟨n, hn, ht⟩ := exists_nsmul_eq_zero_of_rationalMap_eq_zero hz
  exact hinf (isOfFinOrder_of_nilpotent_torsion hx hn ht)

/-- Lift a ring automorphism to the rational tensor product. -/
def rationalAut (C : Type*) [CommRing C] : RingAut C →* RingAut (ℚ ⊗[ℤ] C) where
  toFun g := (Algebra.TensorProduct.congr (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ)
    g.toIntAlgEquiv).toRingEquiv
  map_one' := by
    exact congrArg AlgEquiv.toRingEquiv
      (Algebra.TensorProduct.congr_refl (R := ℤ) (S := ℚ) (A := ℚ) (B := C))
  map_mul' g h := by
    exact congrArg AlgEquiv.toRingEquiv
      (Algebra.TensorProduct.congr_trans (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ)
        (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) h.toIntAlgEquiv g.toIntAlgEquiv)

@[simp] theorem rationalAut_tmul (g : RingAut C) (q : ℚ) (x : C) :
    rationalAut C g (q ⊗ₜ[ℤ] x) = q ⊗ₜ[ℤ] g x := rfl

@[simp] theorem rationalAut_map (g : RingAut C) (x : C) :
    rationalAut C g (rationalMap C x) = rationalMap C (g x) :=
  rationalAut_tmul g 1 x

@[simp] theorem rationalAut_algebraMap (g : RingAut C) (q : ℚ) :
    rationalAut C g (algebraMap ℚ (ℚ ⊗[ℤ] C) q) = algebraMap ℚ (ℚ ⊗[ℤ] C) q := by
  change rationalAut C g (q ⊗ₜ[ℤ] (1 : C)) = q ⊗ₜ[ℤ] (1 : C)
  rw [rationalAut_tmul, map_one]

variable {R : Type*} [CommRing R]

/-- Extension of a ring map by rational scalars. -/
def rationalHom (f : R →+* C) : ℚ ⊗[ℤ] R →+* ℚ ⊗[ℤ] C :=
  (Algebra.TensorProduct.map (AlgHom.id ℤ ℚ) f.toIntAlgHom).toRingHom

@[simp] theorem rationalHom_tmul (f : R →+* C) (q : ℚ) (r : R) :
    rationalHom f (q ⊗ₜ[ℤ] r) = q ⊗ₜ[ℤ] f r := rfl

@[simp] theorem rationalHom_map (f : R →+* C) (r : R) :
    rationalHom f (rationalMap R r) = rationalMap C (f r) := rfl

theorem rationalHom_finite (f : R →+* C) (hf : f.Finite) : (rationalHom f).Finite :=
  RingHom.Finite.tensorProductMap (AlgHom.Finite.id ℤ ℚ) (g := f.toIntAlgHom) hf

/-- A commuting square of ring maps stays commutative after rationalization. -/
theorem rationalAut_hom (f : R →+* C) (g : RingAut R) (h : RingAut C)
    (hc : ∀ r, h (f r) = f (g r)) (x : ℚ ⊗[ℤ] R) :
    rationalAut C h (rationalHom f x) = rationalHom f (rationalAut R g x) := by
  induction x using TensorProduct.inductionOn with
  | tmul q r => rw [rationalHom_tmul, rationalAut_tmul, rationalAut_tmul,
      rationalHom_tmul, hc]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Use as a local instance for the rationalized algebra extension. -/
abbrev rationalAlgebra (R C : Type*) [CommRing R] [CommRing C] [Algebra R C] :
    Algebra (ℚ ⊗[ℤ] R) (ℚ ⊗[ℤ] C) :=
  (rationalHom (algebraMap R C)).toAlgebra

theorem rationalAlgebra_finite (R C : Type*) [CommRing R] [CommRing C] [Algebra R C]
    [Module.Finite R C] :
    letI := rationalAlgebra R C
    Module.Finite (ℚ ⊗[ℤ] R) (ℚ ⊗[ℤ] C) :=
  rationalHom_finite (algebraMap R C) (RingHom.finite_algebraMap.mpr inferInstance)

theorem rationalAlgebra_tower (R C : Type*) [CommRing R] [CommRing C] [Algebra R C] :
    letI := rationalAlgebra R C
    IsScalarTower ℚ (ℚ ⊗[ℤ] R) (ℚ ⊗[ℤ] C) := by
  let := rationalAlgebra R C
  refine IsScalarTower.of_algebraMap_eq (R := ℚ) (S := ℚ ⊗[ℤ] R) (A := ℚ ⊗[ℤ] C) ?_
  intro q
  change q ⊗ₜ[ℤ] (1 : C) = rationalHom (algebraMap R C) (q ⊗ₜ[ℤ] (1 : R))
  rw [rationalHom_tmul, map_one]

end
end K55
