import K1252.PathSeries

/-! Uniform perturbation bounds and derivative decay. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace K1252.Path

def coordD (x : ℝ) : ℝ := 2 * coord x ^ 2 - coord x

theorem coord_derivative (x : ℝ) : HasDerivAt coord (coordD x) x := by
  have hd := ((Real.hasDerivAt_exp x).const_add 2).inv (by positivity)
  unfold coordD coord
  convert hd using 1
  field_simp
  ring

theorem coordD_bound (x : ℝ) : ‖coordD x‖ ≤ 1 := by
  have hp : 0 < coord x := by unfold coord; positivity
  have he := coord_bound x
  rw [Real.norm_eq_abs, abs_of_pos hp] at he
  rw [Real.norm_eq_abs, abs_le, coordD]
  constructor <;> nlinarith

theorem coordD_top : Tendsto coordD atTop (𝓝 0) := by
  have ht : Tendsto coord atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
      (show Real.exp ≤ (fun x => 2 + Real.exp x) from fun _ => le_add_of_nonneg_left (by norm_num))
      Real.tendsto_exp_atTop)
  unfold coordD
  simpa only [sq, mul_zero, sub_zero] using ((ht.pow 2).const_mul 2).sub ht

theorem coordD_bot : Tendsto coordD atBot (𝓝 0) := by
  have ht : Tendsto coord atBot (𝓝 ((2:ℝ) + 0)⁻¹) :=
    (Real.tendsto_exp_atBot.const_add 2).inv₀ (by norm_num)
  have h := ((ht.pow 2).const_mul 2).sub ht
  norm_num at h
  exact h

private def major (n : ℕ) : ℝ := 2 * (n * (1/2:ℝ)^n)

private theorem major_sum : HasSum major 4 := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one
    (r := (1/2:ℝ)) (by norm_num)).mul_left 2
  norm_num at h
  exact h

private def termD (a : Coeff) (n : ℕ) (x : ℝ) :=
  a n * (n * coord x ^ (n-1) * coordD x)

private theorem termD_bound (a : Coeff) (n : ℕ) (x : ℝ) :
    ‖termD a n x‖ ≤ ‖a‖ * major n * ‖coordD x‖ := by
  have he : (n:ℝ) * (1/2:ℝ)^(n-1) = major n := by
    cases n with
    | zero => simp [major]
    | succ n => simp only [Nat.succ_sub_one, major, pow_succ]; ring
  rw [termD, norm_mul, norm_mul, norm_mul, norm_pow, Real.norm_natCast,
    ← he, mul_assoc ‖a‖]
  gcongr
  · exact a.norm_coe_le_norm _
  · exact coord_bound _

theorem displacement_deriv_bound_aux (a : Coeff) (x : ℝ) :
    ‖deriv (displacement a) x‖ ≤ ‖a‖ * 4 * ‖coordD x‖ := by
  have hd : HasDerivAt (displacement a) (∑' n : ℕ, termD a n x) x := by
    apply hasDerivAt_tsum (g := fun n y => a n * coord y ^ n) (g' := termD a)
      (major_sum.summable.mul_left ‖a‖) _ _ (series_summable a (coord_bound x)) x
    · intro n y
      exact ((coord_derivative y).pow n).const_mul (a n)
    · intro n y
      exact (termD_bound a n y).trans (mul_le_of_le_one_right
        (show 0 ≤ ‖a‖ * major n by unfold major; positivity) (coordD_bound y))
  rw [hd.deriv]
  exact tsum_of_norm_bounded ((major_sum.mul_left ‖a‖).mul_right ‖coordD x‖)
    (fun n => termD_bound a n x)

theorem displacement_deriv_bound (a : Coeff) (x : ℝ) :
    ‖deriv (displacement a) x‖ ≤ ‖a‖ * 4 :=
  (displacement_deriv_bound_aux a x).trans
    (mul_le_of_le_one_right (by positivity) (coordD_bound x))

private theorem deriv_limit (a : Coeff) {F : Filter ℝ}
    (h : Tendsto coordD F (𝓝 0)) :
    Tendsto (deriv (displacement a)) F (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun x => ‖a‖ * 4 * ‖coordD x‖)
    (Eventually.of_forall (displacement_deriv_bound_aux a)) ?_
  simpa only [norm_zero, mul_zero] using h.norm.const_mul (‖a‖ * 4)

theorem displacement_deriv_top (a : Coeff) :
    Tendsto (deriv (displacement a)) atTop (𝓝 0) := deriv_limit a coordD_top

theorem displacement_deriv_bot (a : Coeff) :
    Tendsto (deriv (displacement a)) atBot (𝓝 0) := deriv_limit a coordD_bot

end K1252.Path

