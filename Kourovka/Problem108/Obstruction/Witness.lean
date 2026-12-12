import Obstruction.Group
import Obstruction.Rotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The two small translations and a quarter-turn in a moving coordinate
give a central error. Its nth power stays fixed as the translations shrink.
-/

noncomputable section
open Filter Topology
namespace K108

theorem central (a : ℝ) (g : Motion) : Commute (cen a) g := by
  change (⟨0 + g.vec, a + g.height + omega 0 g.vec, 1 * g.rot⟩ : Motion) =
    ⟨g.vec + g.rot 0, g.height + a + omega g.vec (g.rot 0), g.rot * 1⟩
  simp [omega, add_comm]

theorem cen_pow (a : ℝ) (n : ℕ) : cen a ^ n = cen ((n : ℝ) * a) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; rfl
  | succ n ih =>
    rw [pow_succ, ih]
    change (⟨0 + (0 : V), n * a + a + omega 0 0, (1 : K) * 1⟩ : Motion) = _
    simp [omega, cen, add_mul]

theorem inv_tr (v : V) : (tr v)⁻¹ = tr (-v) := by
  change (⟨-v, -(0 : ℝ), (1 : K)⁻¹⟩ : Motion) = _
  simp [tr]

theorem spin_tr (u : K) (v : V) : spin u * tr v = tr (u v) * spin u := by
  change (⟨0 + u v, 0 + 0 + omega 0 (u v), u * 1⟩ : Motion) =
    ⟨u v + 0, 0 + 0 + omega (u v) 0, 1 * u⟩
  simp [omega]

theorem tr_pair (k : ℕ) (a : ℝ) :
    tr (axis k a) * tr (axis k (-(Complex.I * a))) =
    cen (-2 * a^2) * (tr (axis k (-(Complex.I * a))) * tr (axis k a)) := by
  let v := axis k a
  let w := axis k (-(Complex.I * a))
  have hv : omega v w = -(a^2) := by
    simp [v, w, omega, axis, lp.inner_single_left, RCLike.inner_apply, pow_two]
  have hw : omega w v = a^2 := by
    simp [v, w, omega, axis, lp.inner_single_left, RCLike.inner_apply, pow_two]
  change (⟨v + w, 0 + 0 + omega v w, (1 : K) * 1⟩ : Motion) =
    ⟨0 + (w + v), -2 * a^2 + (0 + 0 + omega w v) + omega 0 (w + v), 1 * (1 * 1)⟩
  rw [hv, hw, zero_add, zero_add, zero_add, zero_add, add_comm v w]
  have h0 : omega 0 (w + v) = 0 := by simp [omega]
  rw [h0, add_zero, one_mul (1 * 1 : K), show -2 * a^2 + a^2 = -(a^2) by ring]

private theorem axis_neg (k : ℕ) (t : ℂ) : axis k (-t) = -axis k t := by
  simp [axis]

def first (a : ℝ) (k : ℕ) : Motion := tr (axis k a)
def second (a : ℝ) (k : ℕ) : Motion := tr (axis k (-(Complex.I * a)))
def quarter (k : ℕ) : Motion := spin (turn k)

theorem shift_first (a : ℝ) (k : ℕ) :
    quarter k * (first a k)⁻¹ = second a k * quarter k := by
  unfold first second quarter
  rw [inv_tr, spin_tr, map_neg, turn_axis, axis_neg]

theorem shift_second (a : ℝ) (k : ℕ) :
    quarter k * second a k = first a k * quarter k := by
  unfold first second quarter
  rw [spin_tr, turn_axis, mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]

theorem rotate_pair (a : ℝ) (k : ℕ) :
    first a k * quarter k * (first a k)⁻¹ =
      cen (-2 * a^2) * (second a k * quarter k * second a k) := by
  rw [mul_assoc, shift_first, ← mul_assoc, show first a k * second a k =
    cen (-2 * a^2) * (second a k * first a k) from tr_pair k a,
    mul_assoc (second a k) (quarter k), shift_second, mul_assoc, mul_assoc]

theorem rotate_twice (a : ℝ) (k : ℕ) :
    second a k * (quarter k * quarter k) * second a k = quarter k * quarter k := by
  have h : second a k * quarter k * first a k = quarter k := by
    rw [← shift_first, inv_mul_cancel_right]
  rw [mul_assoc, mul_assoc (quarter k), shift_second, ← mul_assoc (quarter k),
    ← mul_assoc, ← mul_assoc, h]

private theorem choose_scale (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (a : ℝ), 0 ≤ a ∧ a < ε ∧ (n : ℝ) * (-2 * a^2) = -1 := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε^2 * 2 by positivity)
  refine ⟨m+1, Real.sqrt (1 / ((m : ℝ) + 1) / 2), Real.sqrt_nonneg _, ?_, ?_⟩
  · exact (Real.sqrt_lt' hε).mpr ((div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr hm)
  · rw [Real.sq_sqrt (by positivity), Nat.cast_add, Nat.cast_one]
    field_simp

/-- The central element is independent of the neighbourhood and coordinate. -/
theorem witnesses (U : Set Motion) (hU : U ∈ 𝓝 (1 : Motion)) :
    ∃ (n : ℕ) (z : Motion) (x y r : ℕ → Motion),
      z ^ n = cen (-1) ∧ (∀ g : Motion, Commute z g) ∧
      (∀ k, x k ∈ U ∧ (x k)⁻¹ ∈ U ∧ y k ∈ U) ∧ Tendsto r atTop (𝓝 1) ∧
      (∀ k, x k * r k * (x k)⁻¹ = z * (y k * r k * y k)) ∧
      (∀ k, y k * (r k * r k) * y k = r k * r k) := by
  have hT : tr ⁻¹' U ∈ 𝓝 (0 : V) := (continuous_tr.tendsto 0) hU
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp hT
  obtain ⟨n, a, ha, hlt, hn⟩ := choose_scale ε hε
  refine ⟨n, cen (-2 * a^2), first a, second a, quarter, ?_, central _, ?_, ?_,
    rotate_pair a, rotate_twice a⟩
  · rw [cen_pow, hn]
  · intro k
    have small (v : V) (hv : ‖v‖ = a) : tr v ∈ U := by
      apply hs
      rwa [Metric.mem_ball, dist_zero_right, hv]
    unfold first second
    rw [inv_tr]
    refine ⟨small _ ?_, small _ ?_, small _ ?_⟩ <;>
      simp [axis, lp.norm_single (by norm_num : (0 : ENNReal) < 2), Real.norm_of_nonneg ha]
  · exact (continuous_spin.tendsto 1).comp turn_tendsto

end K108
