import K55.SlopeList

/-! Taking logarithms gives rational joint slopes and determinant identities. -/

noncomputable section
set_option autoImplicit false

namespace K55

open Module Finset
variable {K E : Type*} [NormedField K] [AddCommGroup E] [Module K E] {θ : ℝ}

def logWeight (θ x : ℝ) := Real.log x / θ

lemma logWeight_mul (θ : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logWeight θ (x*y) = logWeight θ x + logWeight θ y := by
  unfold logWeight
  rw [Real.log_mul hx.ne' hy.ne',add_div]

lemma logWeight_inj (hθ : θ < 0) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : logWeight θ x = logWeight θ y) : x = y := by
  unfold logWeight at h
  exact Real.log_injOn_pos hx hy ((div_left_inj' hθ.ne).mp h)

lemma logWeight_anti (hθ : θ < 0) {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    logWeight θ y ≤ logWeight θ x :=
  by
    unfold logWeight
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right (Real.log_le_log hx h) (inv_nonpos.mpr hθ.le)

lemma ScaleValue.rational {r : ℝ} (hr : ScaleValue K r)
    (hθ : θ < 0) (hv : ∀ a : K, a ≠ 0 → ∃ z : ℚ, Real.log ‖a‖ = θ * z) :
    ∃ z : ℚ, logWeight θ r = z := by
  obtain ⟨hr,d,a,hd,ha⟩ := hr
  have ha' : a ≠ 0 := norm_ne_zero_iff.mp (by rw [← ha]; positivity)
  obtain ⟨z,hz⟩ := hv a ha'
  rw [← ha,Real.log_pow] at hz
  refine ⟨z / d, ?_⟩
  unfold logWeight
  push_cast
  rw [div_eq_div_iff hθ.ne (by positivity)]
  rw [mul_comm,hz,mul_comm]

/-- A nonzero seminorm with rational translations of its real logarithmic weights. -/
structure LogWeight (P Q : SlopeOp K E) (θ : ℝ) (t : ℚ × ℚ) where
  p : E → ℝ
  nonneg : ∀ x, 0 ≤ p x
  zero : p 0 = 0
  exists_pos : ∃ x, 0 < p x
  add_le : ∀ x y, p (x+y) ≤ max (p x) (p y)
  smul : ∀ (a : K) x, p (a • x) = ‖a‖ * p x
  left_pos : ∀ x, 0 < p (P x) ↔ 0 < p x
  right_pos : ∀ x, 0 < p (Q x) ↔ 0 < p x
  left : ∀ x, 0 < p x → logWeight θ (p (P x)) = logWeight θ (p x) + t.1
  right : ∀ x, 0 < p x → logWeight θ (p (Q x)) = logWeight θ (p x) + t.2

lemma SlopeImage.log_weight {P Q : SlopeOp K E} {q : K} {t : ℝ × ℝ} {u : ℚ × ℚ}
    (ht : SlopeImage P Q q t) (h1 : 0 < t.1) (h2 : 0 < t.2)
    (he1 : logWeight θ t.1 = u.1) (he2 : logWeight θ t.2 = u.2) :
    Nonempty (LogWeight P Q θ u) := by
  obtain ⟨p,hn,hz,hp,ha,hs,hP,hQ⟩ := ht.seminorm
  refine ⟨⟨p,hn,hz,hp,ha,hs,?_,?_,?_,?_⟩⟩
  · intro x
    rw [hP,mul_pos_iff_of_pos_left h1]
  · intro x
    rw [hQ,mul_pos_iff_of_pos_left h2]
  · intro x hx
    rw [hP,logWeight_mul θ h1 hx,he1,add_comm]
  · intro x hx
    rw [hQ,logWeight_mul θ h2 hx,he2,add_comm]

structure RationalSlopes {ι : Type*} [Fintype ι] [FiniteDimensional K E]
    (P Q : SlopeOp K E) (θ : ℝ) (t : ι → ℚ × ℚ) : Prop where
  sum_fst : ((∑ i, (t i).1 : ℚ) : ℝ) = logWeight θ P.detNorm
  sum_snd : ((∑ i, (t i).2 : ℚ) : ℝ) = logWeight θ Q.detNorm
  weight : ∀ i, Nonempty (LogWeight P Q θ (t i))
  pure : ∀ u : ℚ × ℚ, (∀ i, t i = u) →
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ logWeight θ r = u.1 ∧ logWeight θ s = u.2 ∧
      Scaled P Q (r,s)

section
variable [FiniteDimensional K E] [Nontrivial E]

lemma SlopeList.rational {P Q : SlopeOp K E} {q : K} {l : List (ℝ × ℝ)}
    (hl : SlopeList P Q q l) (hθ : θ < 0)
    (hv : ∀ a : K, a ≠ 0 → ∃ z : ℚ, Real.log ‖a‖ = θ * z) :
    ∃ t : Fin l.length → ℚ × ℚ, RationalSlopes P Q θ t := by
  let a (i : Fin l.length) := l[i.val]
  have ha (i : Fin l.length) : a i ∈ l := List.getElem_mem _
  have h1 (i : Fin l.length) := (hl.value _ (ha i)).1
  have h2 (i : Fin l.length) := (hl.value _ (ha i)).2
  choose r hr using fun i ↦ (h1 i).rational hθ hv
  choose s hs using fun i ↦ (h2 i).rational hθ hv
  let t (i : Fin l.length) := (r i,s i)
  refine ⟨t,?_,?_,?_,?_⟩
  · change ((∑ i, r i : ℚ) : ℝ) = _
    rw [Rat.cast_sum,← hl.prod_fst,← Fin.prod_univ_fun_getElem]
    simp_rw [← hr]
    change (∑ i, logWeight θ (a i).1) = logWeight θ (∏ i, (a i).1)
    unfold logWeight
    rw [Real.log_prod (fun i _ ↦ (h1 i).1.ne'),Finset.sum_div]
  · change ((∑ i, s i : ℚ) : ℝ) = _
    rw [Rat.cast_sum,← hl.prod_snd,← Fin.prod_univ_fun_getElem]
    simp_rw [← hs]
    change (∑ i, logWeight θ (a i).2) = logWeight θ (∏ i, (a i).2)
    unfold logWeight
    rw [Real.log_prod (fun i _ ↦ (h2 i).1.ne'),Finset.sum_div]
  · intro i
    exact (hl.image _ (ha i)).log_weight (h1 i).1 (h2 i).1 (hr i) (hs i)

  · intro u hu
    have hlen : 0 < l.length := by rw [hl.length]; exact finrank_pos
    let j : Fin l.length := ⟨0,hlen⟩
    have hR (i : Fin l.length) : logWeight θ (a i).1 = u.1 :=
      (hr i).trans (congrArg ((↑) : ℚ → ℝ) (congrArg Prod.fst (hu i)))
    have hS (i : Fin l.length) : logWeight θ (a i).2 = u.2 :=
      (hs i).trans (congrArg ((↑) : ℚ → ℝ) (congrArg Prod.snd (hu i)))
    refine ⟨(a j).1,(a j).2,(h1 j).1,(h2 j).1,hR j,hS j,hl.pure (a j) ?_⟩
    intro v hv'
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hv'
    exact Prod.ext
      (logWeight_inj hθ (h1 i).1 (h1 j).1 ((hR i).trans (hR j).symm))
      (logWeight_inj hθ (h2 i).1 (h2 j).1 ((hS i).trans (hS j).symm))

end

theorem exists_rational_slopes {L V : Type*} [NontriviallyNormedField L]
    [IsUltrametricDist L] [CompleteSpace L]
    [AddCommGroup V] [Module L V] [FiniteDimensional L V] [Nontrivial V]
    (P Q : SlopeOp L V) {q : L} (hq : ‖q‖ = 1)
    (hc : ∀ x, P (Q x) = q • Q (P x)) (hθ : θ < 0)
    (hv : ∀ a : L, a ≠ 0 → ∃ z : ℚ, Real.log ‖a‖ = θ * z) :
    ∃ t : Fin (finrank L V) → ℚ × ℚ, RationalSlopes P Q θ t := by
  obtain ⟨l,hl⟩ := exists_slope_list P Q hq hc
  rw [← hl.length]
  exact hl.rational hθ hv

end K55

namespace K55

/-- Vanishing effective slopes give a joint isometry on the full space. -/
theorem RationalSlopes.isometry {K E ι : Type*} [NormedField K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Fintype ι] [Nonempty ι]
    {P Q : SlopeOp K E} {θ : ℝ} {t : ι → ℚ × ℚ} (h : RationalSlopes P Q θ t)
    (hθ : θ < 0) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hz : ∀ i, ((t i).1 : ℝ) + logWeight θ ‖a‖ = 0 ∧
      ((t i).2 : ℝ) + logWeight θ ‖b‖ = 0) :
    ∃ p : SlopeGauge K E, (∀ x, p (a • P x) = p x) ∧ ∀ x, p (b • Q x) = p x := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have ht (j : ι) : t j = t i := by
    apply Prod.ext
    · exact_mod_cast add_right_cancel ((hz j).1.trans (hz i).1.symm)
    · exact_mod_cast add_right_cancel ((hz j).2.trans (hz i).2.symm)
  obtain ⟨r,s,hr,hs,hR,hS,p,hP,hQ⟩ := h.pure (t i) ht
  have h1 : ‖a‖ * r = 1 := by
    apply logWeight_inj hθ (by positivity) zero_lt_one
    rw [logWeight_mul θ (norm_pos_iff.mpr ha) hr,hR,add_comm,(hz i).1]
    simp [logWeight]
  have h2 : ‖b‖ * s = 1 := by
    apply logWeight_inj hθ (by positivity) zero_lt_one
    rw [logWeight_mul θ (norm_pos_iff.mpr hb) hs,hS,add_comm,(hz i).2]
    simp [logWeight]
  change ∀ x, p (P x) = r * p x at hP
  change ∀ x, p (Q x) = s * p x at hQ
  exact ⟨p,fun x ↦ by rw [p.smul,hP,← mul_assoc,h1,one_mul],
    fun x ↦ by rw [p.smul,hQ,← mul_assoc,h2,one_mul]⟩

end K55
