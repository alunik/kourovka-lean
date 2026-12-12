import K55.SlopeRadius
import K55.SlopeLimit

/-!
A nonzero cyclic orbit controls the normalized upper-limit norm.
The argument uses completeness only for equivalence of finite-dimensional norms.
-/

noncomputable section
set_option autoImplicit false

namespace K55

open Function Finset Filter

variable {K E : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Nontrivial E]

omit [Nontrivial E] in
/-- The first dependence supplies a growth rate with uniformly bounded but nonvanishing
normalized orbit. A functional detects peaks of the normalized sequence arbitrarily late. -/
theorem SlopeGauge.orbit_radius (p : SlopeGauge K E) (P : SlopeOp K E) (x : E) (hx : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ (∃ D, ∀ n, p.seq P r x n ≤ D) ∧ 0 < p.growth P r x ∧
      ∃ (d : ℕ) (a : K), 0 < d ∧ r ^ d = ‖a‖ := by
  classical
  obtain ⟨d,a,f,hd,ha,hf,hf0⟩ := P.firstRelation x hx
  obtain ⟨r,j,hr,hj,haj,hA,hlt⟩ := P.radius hx hd ha
  obtain ⟨i,_,hi⟩ := exists_max_image (range d) (p.seq P r x) (nonempty_range_iff.mpr hd.ne')
  let D := p.seq P r x i
  have hu : ∀ i < d, p (P^[i] x) ≤ D * r^i := by
    intro i hi'
    exact (div_le_iff₀ (by positivity : 0 < r^i)).mp (hi i (mem_range.mpr hi'))
  have hupper := P.orbitUpper ha hr (p.seq_nonneg P hr x i) hA p p.map_zero
    p.add_le p.smul hu
  have hbound (n : ℕ) : p.seq P r x n ≤ D :=
    (div_le_iff₀ (by positivity : 0 < r^n)).mpr (hupper n)
  refine ⟨r,hr,⟨D,hbound⟩,?_,⟨d-j,a j,by omega,haj.symm⟩⟩
  let g := fun y ↦ ‖f y‖
  have hg0 : g 0 = 0 := by simp [g]
  have hga : ∀ u v, g (u+v) ≤ max (g u) (g v) := by
    intro u v
    unfold g
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  have hgs : ∀ (a : K) v, g (a • v) = ‖a‖ * g v := by
    intro a v
    unfold g
    rw [map_smul,norm_smul]
  let C := g (P^[d-1] x) / r^(d-1)
  have hC : 0 < C := div_pos (norm_pos_iff.mpr hf) (by positivity)
  have heq : C * r^(d-1) = g (P^[d-1] x) := div_mul_cancel₀ _ (by positivity)
  have hu' : ∀ i < d, g (P^[i] x) ≤ C * r^i := by
    intro k hk
    by_cases h : k = d-1
    · rw [h,heq]
    · have he : g (P^[k] x) = 0 := by simp [g,hf0 k (by omega)]
      rw [he]
      positivity
  have hupper' := P.orbitUpper ha hr hC.le hA g hg0 hga hgs hu'
  have hl := P.orbitLower ha hr hC hA hj haj hlt g hg0 hga hgs
    (fun _ ↦ norm_nonneg _) hupper' heq.le
  obtain ⟨M,hM,hfM⟩ := p.coordBound f
  have hfreq : ∃ᶠ n in atTop, C/M ≤ p.seq P r x n := by
    refine hl.mono fun n hn ↦ ?_
    unfold SlopeGauge.seq
    rw [div_le_div_iff₀ hM (by positivity : (0:ℝ) < r^n),mul_comm _ M]
    exact hn.trans (hfM _)
  exact lt_of_lt_of_le (div_pos hC hM) (le_limsup_of_frequently_le hfreq
    (isBoundedUnder_of_eventually_le (Eventually.of_forall hbound)))

/-- Passing to the upper limiting norm for P preserves any exact scale for Q. -/
theorem SlopeGauge.adapt_once (p : SlopeGauge K E) (P Q : SlopeOp K E)
    {q : K} (hq : ‖q‖ = 1) (hc : ∀ x, P (Q x) = q • Q (P x)) (hs : SlopeSimple P Q) :
    ∃ (p' : SlopeGauge K E) (r : ℝ), 0 < r ∧
      (∃ (d : ℕ) (a : K), 0 < d ∧ r^d = ‖a‖) ∧
      (∀ x, p' (P x) = r * p' x) ∧
      ∀ s : ℝ, 0 < s → (∀ x, p (Q x) = s * p x) → ∀ x, p' (Q x) = s * p' x := by
  obtain ⟨u,hu⟩ := exists_ne (0 : E)
  obtain ⟨r,hr,hb',hg,hpow⟩ := p.orbit_radius P u hu
  obtain ⟨C,hC0,hC⟩ := p.opBound Q
  have hb := p.bounded_of_simple P hq hc hs hr hC0 hC hu hb'
  let p' : SlopeGauge K E := {
    toFun := p.growth P r
    nonneg := p.growth_nonneg P hr hb
    zero_iff := p.growth_zero_iff P hr hb hq hc hC0 hC hs hg
    add_le := p.growth_add P hr hb
    smul := p.growth_smul P hr hb }
  exact ⟨p',r,hr,hpow,p.growth_step P hr hb,
    fun _ h0 h ↦ p.growth_other_eq P hr hb hq hc h0 h⟩

/-- A common exact adapted norm. Each scale has a positive integral power
in the field norm group, giving rational slopes in the discretely valued case. -/
theorem exists_adapted_gauge (P Q : SlopeOp K E)
    {q : K} (hq : ‖q‖ = 1) (hc : ∀ x, P (Q x) = q • Q (P x)) (hs : SlopeSimple P Q) :
    ∃ (p : SlopeGauge K E) (r s : ℝ), 0 < r ∧ 0 < s ∧
      (∀ x, p (P x) = r * p x) ∧ (∀ x, p (Q x) = s * p x) ∧
      (∃ (d : ℕ) (a : K), 0 < d ∧ r^d = ‖a‖) ∧
      (∃ (d : ℕ) (a : K), 0 < d ∧ s^d = ‖a‖) := by
  have hq0 : q ≠ 0 := fun h ↦ by simp [h] at hq
  have hq' : ‖q⁻¹‖ = 1 := by rw [norm_inv,hq,inv_one]
  have hc' : ∀ x, Q (P x) = q⁻¹ • P (Q x) := by
    intro x
    rw [hc, inv_smul_smul₀ hq0]
  obtain ⟨p,r,hr,hpr,hp,_⟩ := (SlopeGauge.standard K E).adapt_once P Q hq hc hs
  obtain ⟨p',s,hs',hps,hq'',hh⟩ := p.adapt_once Q P hq' hc' hs.symm
  exact ⟨p',r,s,hr,hs',hh r hr hp,hq'',hpr,hps⟩

end K55
