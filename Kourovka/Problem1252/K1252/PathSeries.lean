import K1252.Path

/-! A complete parameter space of analytic displacements for the graph avoidance theorem. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology Polynomial
open scoped ENNReal NNReal BoundedContinuousFunction
namespace K1252.Path

abbrev Coeff := ℕ →ᵇ ℝ

/-- An analytic injective coordinate with bounded image strictly inside the unit disk. -/
def coord (x : ℝ) : ℝ := (2 + Real.exp x)⁻¹

theorem coord_inj : Function.Injective coord := by
  intro x y h
  exact Real.exp_injective (add_left_cancel (inv_injective h))

theorem coord_bound (x : ℝ) : ‖coord x‖ ≤ 1/2 := by
  have he := Real.exp_pos x
  unfold coord
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), ← one_div]
  gcongr
  linarith

theorem coord_analytic (x : ℝ) : AnalyticAt ℝ coord x := by
  have hh : AnalyticAt ℝ (fun x : ℝ => 2 + Real.exp x) x := by fun_prop
  exact hh.inv (by positivity)

def series (a : Coeff) (x : ℝ) : ℝ := ∑' n : ℕ, a n * x ^ n

theorem series_analytic (a : Coeff) {x : ℝ} (hx : ‖x‖ < 1) :
    AnalyticAt ℝ (series a) x := by
  let p := FormalMultilinearSeries.ofScalars ℝ (a : ℕ → ℝ)
  have hr : 1 ≤ p.radius := by
    have ht := p.le_radius_of_bound ‖a‖ (r := 1) (by
      intro n
      simpa only [p, FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one]
        using a.norm_coe_le_norm n)
    simpa only [ENNReal.coe_one] using ht
  have he : x ∈ Metric.eball (0 : ℝ) p.radius := by
    apply lt_of_lt_of_le _ hr
    simpa [edist_dist,dist_zero_right] using
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hx
  have heq : series a = p.sum := by
    funext z
    simpa only [series,smul_eq_mul,p,FormalMultilinearSeries.ofScalarsSum] using
      (FormalMultilinearSeries.ofScalars_sum_eq (a : ℕ → ℝ) z).symm
  rw [heq]
  exact p.analyticOnNhd x he

theorem series_bound_aux (a : Coeff) {x : ℝ} (hx : ‖x‖ ≤ 1/2) (n : ℕ) :
    ‖a n * x ^ n‖ ≤ ‖a‖ * (1/2 : ℝ)^n := by
  rw [norm_mul,norm_pow]
  exact mul_le_mul (a.norm_coe_le_norm n) (pow_le_pow_left₀ (norm_nonneg _) hx n)
    (by positivity) (norm_nonneg _)

theorem series_summable (a : Coeff) {x : ℝ} (hx : ‖x‖ ≤ 1/2) :
    Summable (fun n : ℕ => a n * x ^ n) :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left ‖a‖)
    (series_bound_aux a hx)

theorem series_bound (a : Coeff) {x : ℝ} (hx : ‖x‖ ≤ 1/2) :
    ‖series a x‖ ≤ ‖a‖ * (1-(1/2 : ℝ))⁻¹ :=
  tsum_of_norm_bounded
    ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left ‖a‖)
    (series_bound_aux a hx)

theorem series_add (a b : Coeff) {x : ℝ} (hx : ‖x‖ ≤ 1/2) :
    series (a+b) x = series a x + series b x := by
  simp only [series, BoundedContinuousFunction.add_apply, add_mul]
  exact (series_summable a hx).tsum_add (series_summable b hx)

def displacement (a : Coeff) (x : ℝ) := series a (coord x)

theorem displacement_analytic (a : Coeff) (x : ℝ) :
    AnalyticAt ℝ (displacement a) x :=
  (series_analytic a ((coord_bound x).trans_lt (by norm_num))).comp (coord_analytic x)

theorem displacement_joint :
    Continuous (fun q : Coeff × ℝ => displacement q.1 q.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨a,x⟩
  have hs : Tendsto (fun q : Coeff × ℝ => series (q.1-a) (coord q.2))
      (𝓝 (a,x)) (𝓝 0) := by
    apply squeeze_zero_norm' (f := fun q : Coeff × ℝ => series (q.1-a) (coord q.2))
      (a := fun q => ‖q.1-a‖ * (1-(1/2 : ℝ))⁻¹)
    · exact Eventually.of_forall fun q => series_bound _ (coord_bound _)
    · have h : Continuous (fun q : Coeff × ℝ => ‖q.1-a‖ * (1-(1/2 : ℝ))⁻¹) := by fun_prop
      simpa using h.continuousAt (x := (a,x)) |>.tendsto
  have hc : Continuous (fun q : Coeff × ℝ => displacement a q.2) :=
    (continuous_iff_continuousAt.mpr (fun y => (displacement_analytic a y).continuousAt)).comp
      continuous_snd
  have h := hs.add (hc.continuousAt (x := (a,x))).tendsto
  rw [zero_add] at h
  apply h.congr'
  filter_upwards with q
  unfold displacement
  rw [← series_add _ _ (coord_bound _), sub_add_cancel]

def polynomialCoeffs : ℝ[X] →ₗ[ℝ] Coeff where
  toFun p := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete p.coeff
    (∑ n ∈ p.support, ‖p.coeff n‖) fun n => by
      by_cases hn : n ∈ p.support
      · exact Finset.single_le_sum (f := fun k => ‖p.coeff k‖) (fun _ _ => norm_nonneg _) hn
      · rw [notMem_support_iff.mp hn, norm_zero]
        exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  map_add' p q := by
    ext n
    exact coeff_add p q n
  map_smul' r p := by
    ext n
    exact coeff_smul r p n

theorem series_polynomial (p : ℝ[X]) (z : ℝ) :
    series (polynomialCoeffs p) z = p.eval z := by
  change (∑' n : ℕ, p.coeff n * z ^ n) = p.eval z
  rw [tsum_eq_sum (s := p.support), eval_eq_sum]
  · rfl
  intro n hn
  rw [notMem_support_iff.mp hn, zero_mul]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def analyticFamily (ι : Type) [Fintype ι] [DecidableEq ι] : Family (ι → Coeff) ι where
  d a i := displacement (a i)
  z := coord
  inj := coord_inj
  dz x := (coord_analytic x).differentiableAt
  dd a i x := (displacement_analytic (a i) x).differentiableAt
  joint i := displacement_joint.comp
    (show Continuous (fun q : (ι → Coeff) × ℝ => (q.1 i, q.2)) by fun_prop)
  vary := by
    intro a m l u
    let P : ι → (Fin m → ℝ) →ₗ[ℝ] Coeff :=
      fun i => polynomialCoeffs.comp (Lagrange.interpolate (block l i) u)
    refine ⟨fun c i => a i + P i c, ?_, ?_, ?_⟩
    · exact (continuous_pi (fun i => continuous_const.add
        (P i).continuous_of_finiteDimensional)).continuousAt
    · ext i
      simp
    · intro c i x
      change series (a i + polynomialCoeffs _) (coord x) = _
      rw [series_add _ _ (coord_bound _), series_polynomial, interp_eq]
      rfl
  translate := by
    intro a
    let r := polynomialCoeffs 1
    refine ⟨fun c i => a i + c i • r, ?_, ?_, ?_⟩
    · exact (continuous_pi fun i => continuous_const.add
        ((continuous_apply i).smul continuous_const)).continuousAt
    · ext i
      simp
    · intro c i x
      have h : c i • r = polynomialCoeffs (C (c i)) := by
        simp only [r, ← map_smul, smul_eq_C_mul, mul_one]
      change displacement (a i + c i • r) x = _
      rw [h]
      unfold displacement
      rw [series_add _ _ (coord_bound _), series_polynomial, eval_C]

theorem exists_analytic_generic (hn : 1 < Fintype.card ι)
    {U : Set (ι → Coeff)} (hu : IsOpen U) (hne : U.Nonempty) :
    ∃ a ∈ U, Generic (fun i => displacement (a i)) ∧
      ∀ i, AnalyticOnNhd ℝ (displacement (a i)) univ := by
  obtain ⟨a,ha,hg⟩ := (analyticFamily ι).exists_generic hn hu hne
  exact ⟨a,ha,hg,fun i x _ => displacement_analytic (a i) x⟩

end K1252.Path

