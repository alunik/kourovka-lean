import K55.SlopePlace

/-! A discrete place of E(t) at t = 0 via the degree valuation of E(1/t). -/

noncomputable section
set_option autoImplicit false
namespace K55.Residue

open scoped Classical
open Polynomial

section
variable {F : Type} [Field F]

private def expDegree (x : RatFunc F) : ℝ :=
  if x = 0 then 0 else Real.exp x.intDegree

private lemma expDegree_nonneg (x : RatFunc F) : 0 ≤ expDegree x := by
  unfold expDegree
  split
  · exact le_rfl
  · exact (Real.exp_pos _).le

private lemma expDegree_ultra (x y : RatFunc F) :
    expDegree (x+y) ≤ max (expDegree x) (expDegree y) := by
  by_cases hx : x = 0
  · rw [hx,zero_add]
    exact le_max_right ..
  by_cases hy : y = 0
  · rw [hy,add_zero]
    exact le_max_left ..
  by_cases hxy : x+y = 0
  · rw [hxy,show expDegree (0 : RatFunc F) = 0 by simp [expDegree]]
    exact (expDegree_nonneg _).trans (le_max_left ..)
  simp only [expDegree,ite_eq_right hx,ite_eq_right hy,ite_eq_right hxy,le_max_iff,Real.exp_le_exp,Int.cast_le]
  exact le_max_iff.mp (RatFunc.intDegree_add_le hy hxy)

private def degreeAbs (F : Type) [Field F] : AbsoluteValue (RatFunc F) ℝ where
  toFun := expDegree
  nonneg' := expDegree_nonneg
  eq_zero' x := by simp [expDegree,Real.exp_ne_zero]
  add_le' x y := (expDegree_ultra _ _).trans (max_le
    (le_add_of_nonneg_right (expDegree_nonneg _))
    (le_add_of_nonneg_left (expDegree_nonneg _)))
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx,expDegree]
    by_cases hy : y = 0
    · simp [hy,expDegree]
    simp only [expDegree,ite_eq_right hx,ite_eq_right hy,ite_eq_right (mul_ne_zero hx hy),
      RatFunc.intDegree_mul hx hy,Int.cast_add,Real.exp_add]

private lemma degreeAbs_apply (x : RatFunc F) (hx : x ≠ 0) :
    degreeAbs F x = Real.exp x.intDegree := ite_eq_right hx

end

private lemma ratFuncEquiv {K : Type} [Field K] (E : Subfield K) (t : K)
    (ht : Transcendental E t) (gen : Subfield.closure ((E : Set K) ∪ {t}) = ⊤) :
    ∃ j : RatFunc E ≃+* K, j RatFunc.X = t⁻¹ ∧ ∀ x : E, j (RatFunc.C x) = (x : K) := by
  have hi : Transcendental E t⁻¹ := fun h ↦ ht (IsAlgebraic.inv_iff.mp h)
  let f : E[X] →+* K := (Polynomial.aeval t⁻¹).toRingHom
  have hf : Function.Injective f := transcendental_iff_injective.mp hi
  let g : RatFunc E →+* K :=
    RatFunc.liftRingHom f (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hf)
  have hX : g RatFunc.X = t⁻¹ := by
    unfold g
    rw [RatFunc.liftRingHom_X]
    exact aeval_X t⁻¹
  have hC (x : E) : g (RatFunc.C x) = (x : K) := by
    unfold g
    rw [RatFunc.liftRingHom_C]
    exact aeval_C t⁻¹ x
  have hle : Subfield.closure ((E : Set K) ∪ {t}) ≤ g.fieldRange := by
    apply Subfield.closure_le.mpr
    rintro x (hx|rfl)
    · exact RingHom.mem_fieldRange.mpr ⟨RatFunc.C ⟨x,hx⟩,hC _⟩
    · exact RingHom.mem_fieldRange.mpr ⟨RatFunc.X⁻¹,by rw [map_inv₀,hX,inv_inv]⟩
  rw [gen] at hle
  have hg : Function.Surjective g := fun x ↦ RingHom.mem_fieldRange.mp (hle (by trivial))
  exact ⟨RingEquiv.ofBijective g ⟨g.injective,hg⟩,hX,hC⟩

theorem exists_small_place {K : Type} [Field K] (E : Subfield K) (t : K)
    (ht : Transcendental E t) (gen : Subfield.closure ((E : Set K) ∪ {t}) = ⊤) :
    ∃ w : SlopePlace K, w.θ = -1 ∧ w.v t = Real.exp (-1) ∧
      (∀ x ∈ E, x ≠ 0 → w.v x = 1) ∧
      ∀ x : K, x ≠ 0 → ∃ z : ℤ, Real.log (w.v x) = w.θ * z := by
  obtain ⟨j,hX,hC⟩ := ratFuncEquiv E t ht gen
  let v := (degreeAbs E).comp (f := j.symm.toRingHom) j.symm.injective
  have eq (x : K) : v x = degreeAbs E (j.symm x) := rfl
  have he (x : K) (hx : x ≠ 0) :
      Real.log (v x) = ((j.symm x).intDegree : ℝ) := by
    rw [eq,degreeAbs_apply _ ((map_ne_zero j.symm).mpr hx),Real.log_exp]
  have hv : v t⁻¹ = Real.exp 1 := by
    rw [eq,← hX,j.symm_apply_apply,degreeAbs_apply _ RatFunc.X_ne_zero,
      RatFunc.intDegree_X,Int.cast_one]
  let w : SlopePlace K := {
    v := v
    ultra := by
      intro x y
      rw [eq,eq,eq,map_add]
      exact expDegree_ultra _ _
    big := ⟨t⁻¹,by rw [hv]; exact Real.one_lt_exp_iff.mpr zero_lt_one⟩
    θ := -1
    neg := neg_lt_zero.mpr zero_lt_one
    rational := by
      intro x hx
      exact ⟨-((j.symm x).intDegree : ℚ),by rw [he x hx]; push_cast; ring⟩ }
  refine ⟨w,rfl,?_,?_,?_⟩
  · change v t = _
    rw [Real.exp_neg,← hv,map_inv₀,inv_inv]
  · intro x hx hne
    change v x = 1
    rw [eq,degreeAbs_apply _ ((map_ne_zero j.symm).mpr hne)]
    have h : j.symm x = RatFunc.C ⟨x,hx⟩ := j.symm_apply_eq.mpr (hC ⟨x,hx⟩).symm
    rw [h,RatFunc.intDegree_C,Int.cast_zero,Real.exp_zero]
  · intro x hx
    change ∃ z : ℤ, Real.log (v x) = -1 * z
    exact ⟨-(j.symm x).intDegree,by rw [he x hx,Int.cast_neg]; ring⟩

end K55.Residue
