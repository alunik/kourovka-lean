import K20111.Order
import Mathlib.RingTheory.MvPowerSeries.Derivative

/-! Formal directional derivatives and the three-term identity in characteristic three. -/

noncomputable section
open MvPowerSeries
namespace K20111

def directional (v : V) (f : R) : R :=
  v false * pderiv false f + v true * pderiv true f

def bracket (v w : V) : V := fun i => directional v (w i) - directional w (v i)

theorem directional_X (v : V) (i : Bool) : directional v (X i) = v i := by
  cases i <;> simp [directional]

theorem directional_mul (v : V) (f g : R) :
    directional v (f*g) = f * directional v g + g * directional v f := by
  simp only [directional, Derivation.leibniz, smul_eq_mul]
  ring

theorem directional_sub (v : V) (f g : R) :
    directional v (f-g) = directional v f - directional v g := by
  simp only [directional, map_sub, mul_sub]
  ring

theorem sub_directional (v w : V) (f : R) :
    directional (v-w) f = directional v f - directional w f := by
  simp only [directional, Pi.sub_apply, sub_mul]
  ring

theorem O.partial {n : ℕ} {f : R} (hf : O n f) (i : Bool) : O (n-1) (pderiv i f) := by
  apply nat_le_order
  intro a ha
  have h : Finsupp.degree (a + Finsupp.single i 1) < n := by
    rw [map_add, Finsupp.degree_single]; omega
  rw [coeff_pderiv, coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr h) hf), zero_mul]

theorem Deep.directional {m n : ℕ} {v : V} {f : R} (hv : Deep m v) (hf : O n f) :
    O (m + (n-1)) (K20111.directional v f) :=
  ((hv false).mul (hf.partial false)).add ((hv true).mul (hf.partial true))

private theorem bracket_add_left (v w u : V) :
    bracket (v+w) u = bracket v u + bracket w u := by
  funext i
  simp only [bracket, directional, Pi.add_apply, map_add]
  ring

private theorem bracket_X_right (v w : V) (i : Bool) :
    bracket v ((X i : R) • w) = (X i : R) • bracket v w + v i • w := by
  funext j
  simp only [bracket, Pi.add_apply, Pi.smul_apply, smul_eq_mul, directional_mul, directional_X]
  simp only [directional, Pi.smul_apply, smul_eq_mul]
  ring

private theorem bracket_X_left (v w : V) (i : Bool) :
    bracket ((X i : R) • v) w = (X i : R) • bracket v w - w i • v := by
  funext j
  simp only [bracket, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, directional_mul, directional_X]
  simp only [directional, Pi.smul_apply, smul_eq_mul]
  ring

private theorem three_zero : (3 : R) = 0 := by
  have h : (3 : k) = 0 := by decide
  simpa only [map_ofNat, map_zero] using congrArg (C : k →+* R) h

private theorem two_eq_neg_one : (2 : R) = -1 := by
  rw [eq_neg_iff_add_eq_zero]
  convert three_zero using 1
  ring

private theorem bracket_three_aux (v w u : V) (i : Bool) :
    bracket (bracket v w) ((X i : R) • (X i : R) • u) +
    bracket (bracket v ((X i : R) • w)) ((X i : R) • u) +
    bracket (bracket v ((X i : R) • (X i : R) • w)) u =
      (v i * w i) • u + u i • v i • w := by
  have h : bracket v ((X i : R) • (X i : R) • w) =
      (X i : R) • (X i : R) • bracket v w +
       ((X i : R) • v i • w + (X i : R) • v i • w) := by
    rw [bracket_X_right, bracket_X_right, smul_add, smul_comm (v i), add_assoc]
  rw [h]
  simp only [bracket_X_right, bracket_X_left, bracket_add_left]
  funext l
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring_nf
  simp [three_zero, two_eq_neg_one]

def factor (i j : Bool) : R := if j = i then -1 else 1

theorem factor_sq (i j : Bool) : factor i j * factor i j = 1 := by
  unfold factor; split <;> simp

private theorem vec_mul_X (i j : Bool) (F : R) :
    vec j (F * X i) = (X i : R) • vec j F := by
  funext l
  simp [vec, mul_ite, mul_comm]

theorem bracket_three (v : V) (i j : Bool) (F H : R) :
    bracket (bracket v (vec i F)) (vec j (H * X i ^ 2)) +
    bracket (bracket v (vec i (F * X i))) (vec j (H * X i)) +
    bracket (bracket v (vec i (F * X i ^ 2))) (vec j H) =
      vec j (factor i j * F * H * v i) := by
  simp only [sq, ← mul_assoc, vec_mul_X, bracket_three_aux]
  funext l
  by_cases h : j = i
  · subst j
    by_cases hl : l = i
    · subst l
      simp [vec, factor]
      rw [show v i * F * H + H * (v i * F) = 2 * (F * H * v i) by ring, two_eq_neg_one]
      ring
    · simp [vec, hl]
  · by_cases hl : l = j <;> simp [vec, factor, h, Ne.symm h, hl]
    ring

end K20111
