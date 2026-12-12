import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith

/-!
# Estimates for homogeneous quasimorphisms

For a product of commutators followed by conjugates of powers of a fixed
element, charge at most two defects per commutator and one per conjugate.
This convention also covers an empty list of either kind.
-/

namespace K2148

/-- A homogeneous real quasimorphism with specified defect bound. -/
structure HQ {E : Type} [Group E] (q : E → ℝ) (D : ℝ) : Prop where
  nonneg : 0 ≤ D
  defect : ∀ x y, |q (x * y) - q x - q y| ≤ D
  hom : ∀ x (j : ℤ), q (x ^ j) = j * q x

/-- Ordered product of the commutators in the list. -/
def handles {E : Type} [Group E] (L : List (E × E)) : E :=
  (L.map fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹).prod

/-- Ordered product of conjugates of integer powers of `u`. -/
def holes {E : Type} [Group E] (T : List (E × ℤ)) (u : E) : E :=
  (T.map fun p => p.1 * u ^ p.2 * p.1⁻¹).prod

namespace HQ

variable {E : Type} [Group E] {q : E → ℝ} {D : ℝ}

theorem one (h : HQ q D) : q 1 = 0 := by
  simpa using h.hom 1 0

theorem inv (h : HQ q D) (x : E) : q x⁻¹ = -q x := by
  simpa using h.hom x (-1)

/-- A uniform bound on all integer multiples forces a real number to vanish. -/
private theorem eq_zero_of_int_mul_bound {a B : ℝ}
    (h : ∀ n : ℤ, |(n : ℝ) * a| ≤ B) : a = 0 := by
  by_contra ha
  obtain ⟨n, hn⟩ := exists_int_gt (B / |a|)
  have hlt := (div_lt_iff₀ (abs_pos.mpr ha)).mp hn
  have hle := h n
  rw [abs_mul] at hle
  exact hlt.not_ge ((mul_le_mul_of_nonneg_right (le_abs_self (n : ℝ)) (abs_nonneg a)).trans hle)

theorem conj (h : HQ q D) (x y : E) : q (x * y * x⁻¹) = q y := by
  apply sub_eq_zero.mp
  apply eq_zero_of_int_mul_bound (B := 2 * D)
  intro n
  rw [mul_sub, ← h.hom, ← h.hom, conj_zpow]
  have ha := abs_le.mp (h.defect x (y ^ n))
  have hb := abs_le.mp (h.defect (x * y ^ n) x⁻¹)
  rw [h.inv] at hb
  exact abs_le.mpr ⟨by linarith only [ha.1, hb.1], by linarith only [ha.2, hb.2]⟩

theorem add_of_commute (h : HQ q D) {x y : E} (hc : Commute x y) :
    q (x * y) = q x + q y := by
  apply sub_eq_zero.mp
  apply eq_zero_of_int_mul_bound (B := D)
  intro n
  rw [mul_sub, mul_add, ← h.hom, ← h.hom, ← h.hom, hc.mul_zpow, ← sub_sub]
  exact h.defect _ _

/-- A lift may be shifted by a central power to make its value at most half in absolute value. -/
theorem round (h : HQ q D) {z x : E} (hz : q z = 1) (hc : Commute x z) :
    ∃ j : ℤ, |q (x * z ^ j)| ≤ 1 / 2 := by
  refine ⟨-_root_.round (q x), ?_⟩
  rw [h.add_of_commute (hc.zpow_right _), h.hom, hz, mul_one, Int.cast_neg, ← sub_eq_add_neg]
  exact abs_sub_round _

theorem comm_bound (h : HQ q D) (x y : E) : |q (x * y * x⁻¹ * y⁻¹)| ≤ D := by
  simpa only [h.conj, h.inv, sub_neg_eq_add, sub_add_cancel] using
    h.defect (x * y * x⁻¹) y⁻¹

theorem mul_bound (h : HQ q D) (x y : E) : |q (x * y)| ≤ |q x| + |q y| + D := by
  have hd := abs_le.mp (h.defect x y)
  exact abs_le.mpr
    ⟨by linarith only [hd.1, neg_le_abs (q x), neg_le_abs (q y)],
     by linarith only [hd.2, le_abs_self (q x), le_abs_self (q y)]⟩

theorem handles_mul_bound (h : HQ q D) (L : List (E × E)) (x : E) :
    |q (handles L * x)| ≤ 2 * (L.length : ℝ) * D + |q x| := by
  induction L with
  | nil => simp [handles]
  | cons p L ih =>
    have step : handles (p :: L) = p.1 * p.2 * p.1⁻¹ * p.2⁻¹ * handles L := by
      simp only [handles, List.map_cons, List.prod_cons]
    rw [step, mul_assoc, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [h.mul_bound (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) (handles L * x),
      h.comm_bound p.1 p.2, ih]

theorem handles_bound (h : HQ q D) (L : List (E × E)) :
    |q (handles L)| ≤ 2 * (L.length : ℝ) * D := by
  simpa only [mul_one, h.one, abs_zero, add_zero] using h.handles_mul_bound L 1

theorem holes_bound (h : HQ q D) {u : E} (hu : |q u| ≤ 1 / 2) (T : List (E × ℤ)) :
    |q (holes T u)| ≤ (T.length : ℝ) * D +
      ((T.map Prod.snd).map fun a : ℤ => |(a : ℝ)|).sum / 2 := by
  induction T with
  | nil => simp [holes, h.one]
  | cons p T ih =>
    have hs : |q (p.1 * u ^ p.2 * p.1⁻¹)| ≤ |(p.2 : ℝ)| / 2 := by
      rw [h.conj, h.hom, abs_mul, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
    have step : holes (p :: T) u = p.1 * u ^ p.2 * p.1⁻¹ * holes T u := by
      simp only [holes, List.map_cons, List.prod_cons]
    rw [step, List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons,
      List.map_cons, List.sum_cons]
    linarith only [h.mul_bound (p.1 * u ^ p.2 * p.1⁻¹) (holes T u), hs, ih]

theorem handle_bound (h : HQ q D) {z : E} {r : ℤ} {L : List (E × E)}
    (hz : q z = 1) (hrel : z ^ r = handles L) :
    |(r : ℝ)| ≤ 2 * (L.length : ℝ) * D := by
  simpa only [← hrel, h.hom, hz, mul_one] using h.handles_bound L

theorem bound (h : HQ q D) {z u : E} {r : ℤ} {L : List (E × E)} {T : List (E × ℤ)}
    (hz : q z = 1) (hu : |q u| ≤ 1 / 2) (hrel : z ^ r = handles L * holes T u) :
    |(r : ℝ)| ≤ (2 * (L.length : ℝ) + (T.length : ℝ)) * D +
      ((T.map Prod.snd).map fun a : ℤ => |(a : ℝ)|).sum / 2 := by
  have hq := h.handles_mul_bound L (holes T u)
  rw [← hrel, h.hom, hz, mul_one] at hq
  linarith only [hq, h.holes_bound hu T]

end HQ

end K2148
