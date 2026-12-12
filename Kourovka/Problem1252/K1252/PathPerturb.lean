import K1252.PathDeriv

/-! Arbitrarily small analytic perturbations of an initial analytic curve. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace K1252.Path

variable {ι A : Type} [DecidableEq ι] [TopologicalSpace A]

def Family.addBase (F : Family A ι) {d₀ : ι → ℝ → ℝ}
    (hd : ∀ i, Differentiable ℝ (d₀ i)) : Family A ι where
  d a i x := d₀ i x + F.d a i x
  z := F.z
  inj := F.inj
  dz := F.dz
  dd a i := (hd i).add (F.dd a i)
  joint i := ((hd i).continuous.comp continuous_snd).add (F.joint i)
  vary := by
    intro a m l u
    obtain ⟨f,hc,hz,hf⟩ := F.vary a l u
    refine ⟨f,hc,hz,fun c i x => ?_⟩
    rw [hf,add_assoc]
  translate := by
    intro a
    obtain ⟨f,hc,hz,hf⟩ := F.translate a
    refine ⟨f,hc,hz,fun c i x => ?_⟩
    rw [hf,add_assoc]

variable [Fintype ι]

/-- Bounded analytic displacements giving increasing diffeomorphisms, with a
derivative tending to zero at both ends. -/
structure Controlled (d : ℝ → ℝ) : Prop where
  analytic : ∀ x, AnalyticAt ℝ d x
  bounded : ∃ M : ℝ, ∀ x, ‖d x‖ ≤ M
  slope : ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ 1 + deriv d x
  deriv_top : Tendsto (deriv d) atTop (𝓝 0)
  deriv_bot : Tendsto (deriv d) atBot (𝓝 0)

theorem Controlled.add_small {d : ℝ → ℝ} (h : Controlled d)
    {δ : ℝ} (hδ : 0 < δ) (hm : ∀ x, δ ≤ 1 + deriv d x)
    {a : Coeff} (ha : ‖a‖ * 4 < δ) :
    Controlled (fun x => d x + displacement a x) := by
  have he : deriv (fun x => d x + displacement a x) = fun x =>
      deriv d x + deriv (displacement a) x := by
    funext x
    exact deriv_fun_add (h.analytic x).differentiableAt (displacement_analytic a x).differentiableAt
  refine ⟨fun x => (h.analytic x).add (displacement_analytic a x), ?_, ?_, ?_, ?_⟩
  · obtain ⟨M,hM⟩ := h.bounded
    exact ⟨M + ‖a‖ * (1-(1/2:ℝ))⁻¹,fun x => (norm_add_le _ _).trans
      (add_le_add (hM x) (series_bound a (coord_bound x)))⟩
  · refine ⟨δ - ‖a‖ * 4, sub_pos.mpr ha,fun x => ?_⟩
    rw [he]
    have hb := displacement_deriv_bound a x
    rw [Real.norm_eq_abs,abs_le] at hb
    linarith [hb.1, hm x]
  · rw [he]
    simpa using h.deriv_top.add (displacement_deriv_top a)
  · rw [he]
    simpa using h.deriv_bot.add (displacement_deriv_bot a)

/-- Every controlled tuple admits a generic controlled perturbation within any positive
uniform error, simultaneously for the whole nonzero time axis. -/
theorem exists_controlled_near (hn : 1 < Fintype.card ι)
    {d₀ : ι → ℝ → ℝ} (hd : ∀ i, Controlled (d₀ i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ι → ℝ → ℝ, Generic d ∧ (∀ i, Controlled (d i)) ∧
      (∀ i x, ‖d i x - d₀ i x‖ < ε) ∧
      ∀ i x, ‖deriv (d i) x - deriv (d₀ i) x‖ < ε := by
  choose δ hδ hmin using fun i => (hd i).slope
  let U := ⋂ i, {a : ι → Coeff | ‖a i‖ * 4 < min (δ i) ε}
  have hu : IsOpen U :=
    isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  have hz : (0 : ι → Coeff) ∈ U :=
    mem_iInter.mpr fun i => by simp [hδ i,hε]
  let F := (analyticFamily ι).addBase (d₀ := d₀)
    (fun i x => ((hd i).analytic x).differentiableAt)
  obtain ⟨a,ha,hg⟩ := F.exists_generic hn hu ⟨0,hz⟩
  have hb (i : ι) : ‖a i‖ * 4 < δ i ∧ ‖a i‖ * 4 < ε :=
    lt_min_iff.mp (mem_iInter.mp ha i)
  refine ⟨fun i x => d₀ i x + displacement (a i) x,hg,
    fun i => (hd i).add_small (hδ i) (hmin i) (hb i).1,?_,?_⟩
  · intro i x
    rw [add_sub_cancel_left]
    refine (series_bound (a i) (coord_bound x)).trans_lt ?_
    norm_num
    linarith [(hb i).2,norm_nonneg (a i)]
  · intro i x
    rw [deriv_fun_add ((hd i).analytic x).differentiableAt
      (displacement_analytic (a i) x).differentiableAt, add_sub_cancel_left]
    exact (displacement_deriv_bound (a i) x).trans_lt (hb i).2

end K1252.Path
