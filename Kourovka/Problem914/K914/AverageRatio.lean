import K914.PairSupport

/-! # Ratios of two displacements in a pair chart -/

set_option autoImplicit false

namespace K914.Average

open scoped commutatorElement

variable {G : Type*} [Group G] {A B : Subgroup G} {R : Type*} [NonUnitalCommRing R]
  (C : PairChart A B R)

/-- Centralizing a ratio fixes the difference of the associated operators. -/
theorem ratio_fixed (d e : A) (g : B) (hc : Commute ((d:G) * (e:G)⁻¹) (g:G)) (z : R) :
    C.right g ((C.left d - 1) z - (C.left e - 1) z) =
      (C.left d - 1) z - (C.left e - 1) z := by
  let t := d * e⁻¹
  have hzero : C.comm t g = 0 := by
    have he : C.emb (Multiplicative.ofAdd (C.comm t g)) = C.emb 1 := by
      rw [C.comm_val, map_one]
      exact hc.commutator_eq
    exact congrArg Multiplicative.toAdd (C.emb_inj he)
  have hcomm : Commute (C.left t - 1) (C.right g - 1) :=
    ((C.commute t g).sub_left (Commute.one_left _)).sub_right (Commute.one_right _)
  have hmul : ((C.left t - 1) * (C.right g - 1)) (C.left e z) = 0 := by
    apply neg_eq_zero.mp
    rw [← C.comm_mul, hzero, zero_mul]
  rw [hcomm.eq] at hmul
  have ht : C.left t (C.left e z) = C.left d z := by
    change (C.left t * C.left e) z = _
    rw [← map_mul, show t * e = d from inv_mul_cancel_right d e]
  change C.right g (C.left t (C.left e z) - C.left e z) -
    (C.left t (C.left e z) - C.left e z) = 0 at hmul
  rw [ht, sub_eq_zero] at hmul
  change C.right g ((C.left d z - z) - (C.left e z - z)) = (C.left d z - z) - (C.left e z - z)
  rw [sub_sub_sub_cancel_right, hmul]

/-- A ratio in the projected kernel is determined by its action on the
remaining primary components. -/
theorem eq_of_ratio_ker (hfin : ∀ x : R, IsOfFinAddOrder x) {σ : Set ℕ} (d e : A)
    (hk : PairKer σ A B ((d:G) * (e:G)⁻¹))
    (he : ∀ z : R, PairOps.AddPi σ z → (C.left d - 1) z = (C.left e - 1) z) :
    d = e := by
  apply mul_inv_eq_one.mp
  refine C.ker_left_eq_one (u := d * e⁻¹) hfin hk ?_
  intro z hz
  have h := he _ (hz.map (C.left e⁻¹))
  change (C.left d * C.left e⁻¹) z - C.left e⁻¹ z =
    (C.left e * C.left e⁻¹) z - C.left e⁻¹ z at h
  rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, AddMonoid.End.one_apply] at h
  change C.left (d * e⁻¹) z - z = 0
  apply sub_eq_zero.mpr
  simpa only [sub_add_cancel] using congrArg (· + C.left e⁻¹ z) h

end K914.Average
