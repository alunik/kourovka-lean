import Mathlib

/-! An analytic approximation of the positive part and elementary bounds on it. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open Set Filter Topology
namespace K1252.Path

def tip (r a x : ℝ) := r * Real.log (1 + Real.exp ((x - a) / r))
def gate (r a x : ℝ) := 1 - (1 + Real.exp ((x - a) / r))⁻¹

theorem tip_analytic (r a x : ℝ) : AnalyticAt ℝ (tip r a) x := by
  have he : AnalyticAt ℝ (fun y : ℝ => 1 + Real.exp ((y - a) / r)) x := by
    simp only [div_eq_mul_inv]
    fun_prop
  have hl := (he.contDiffAt.log (by positivity)).analyticAt
  exact analyticAt_const.mul hl

theorem tip_deriv {r : ℝ} (hr : 0 < r) (a x : ℝ) :
    HasDerivAt (tip r a) (gate r a x) x := by
  have hd := (((((hasDerivAt_id' x).sub_const a).div_const r).exp.const_add 1).log
    (by positivity)).const_mul r
  unfold tip gate
  convert hd using 1
  field_simp
  ring

theorem gate_bounds (r a x : ℝ) : 0 ≤ gate r a x ∧ gate r a x ≤ 1 := by
  unfold gate
  exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ (le_add_of_nonneg_right
    (Real.exp_pos _).le)), sub_le_self _ (by positivity)⟩

theorem gate_anti {r a b : ℝ} (hr : 0 < r) (hab : a ≤ b) (x : ℝ) :
    gate r b x ≤ gate r a x := by
  unfold gate
  apply sub_le_sub_left
  rw [← one_div, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  gcongr

theorem gate_top {r : ℝ} (hr : 0 < r) (a : ℝ) :
    Tendsto (gate r a) atTop (𝓝 1) := by
  have hx : Tendsto (fun x : ℝ => (x - a) / r) atTop atTop :=
    tendsto_atTop.2 fun c => eventually_atTop.2 ⟨c*r+a,fun x hx =>
      (le_div_iff₀ hr).2 (by linarith)⟩
  have he : Tendsto (fun x : ℝ => 1 + Real.exp ((x - a) / r)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
      (Real.tendsto_exp_atTop.comp hx)
  unfold gate
  simpa only [sub_zero,Function.comp_apply] using
    (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_inv_atTop_zero.comp he)

theorem gate_bot {r : ℝ} (hr : 0 < r) (a : ℝ) :
    Tendsto (gate r a) atBot (𝓝 0) := by
  have hx : Tendsto (fun x : ℝ => (x - a) / r) atBot atBot :=
    tendsto_atBot.2 fun c => eventually_atBot.2 ⟨c*r+a,fun x hx =>
      (div_le_iff₀ hr).2 (by linarith)⟩
  have he := ((Real.tendsto_exp_atBot.comp hx).const_add 1).inv₀ (by norm_num)
  unfold gate
  simpa only [add_zero, inv_one, sub_self,Function.comp_apply] using (tendsto_const_nhds (x := (1:ℝ))).sub he

private theorem softplus_bounds (z : ℝ) :
    max z 0 ≤ Real.log (1 + Real.exp z) ∧
    Real.log (1 + Real.exp z) ≤ max z 0 + 1 := by
  constructor
  · apply max_le
    · exact (Real.le_log_iff_exp_le (by positivity)).mpr (le_add_of_nonneg_left zero_le_one)
    · exact Real.log_nonneg (le_add_of_nonneg_right (Real.exp_pos _).le)
  · rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
    have h₁ : 1 ≤ Real.exp (max z 0) := Real.one_le_exp (le_max_right _ _)
    have h₂ := Real.exp_le_exp.mpr (le_max_left z 0)
    have h₃ : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    nlinarith

theorem tip_bounds {r : ℝ} (hr : 0 < r) (a x : ℝ) :
    max (x-a) 0 ≤ tip r a x ∧ tip r a x ≤ max (x-a) 0 + r := by
  obtain ⟨h₁,h₂⟩ := softplus_bounds ((x-a)/r)
  have he : r * max ((x-a)/r) 0 = max (x-a) 0 := by
    rw [mul_max_of_nonneg _ _ hr.le, mul_zero, mul_div_cancel₀ _ hr.ne']
  have h := mul_le_mul_of_nonneg_left h₁ hr.le
  have h' := mul_le_mul_of_nonneg_left h₂ hr.le
  rw [he] at h
  rw [mul_add, he, mul_one] at h'
  exact ⟨h,h'⟩

theorem tip_limit (a x : ℝ) :
    Tendsto (fun r => tip r a x) (𝓝[>] 0) (𝓝 (max (x-a) 0)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun r => max (x-a) 0 + r) (𝓝[>] (0:ℝ)) (𝓝 (max (x-a) 0)) by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := max (x-a) 0)).add
          (show Tendsto (fun r => r) (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds))
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (tip_bounds hr a x).1
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (tip_bounds hr a x).2

theorem tip_gap {r a b : ℝ} (hr : 0 < r) (hab : a ≤ b) (x : ℝ) :
    ‖tip r a x - tip r b x‖ ≤ b - a + r := by
  obtain ⟨ha,ha'⟩ := tip_bounds hr a x
  obtain ⟨hb,hb'⟩ := tip_bounds hr b x
  rw [Real.norm_eq_abs, abs_le]
  rcases le_total x a with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)] at ha ha'
    rw [max_eq_right (sub_nonpos.mpr (h.trans hab))] at hb hb'
    constructor <;> linarith
  · rw [max_eq_left (sub_nonneg.mpr h)] at ha ha'
    rcases le_total x b with h'|h'
    · rw [max_eq_right (sub_nonpos.mpr h')] at hb hb'
      constructor <;> linarith
    · rw [max_eq_left (sub_nonneg.mpr h')] at hb hb'
      constructor <;> linarith

end K1252.Path

