import K55.SlopeRational

/-! Monotone rounding to rational weights preserves both joint translations
and every integral shift of a scalar. -/

noncomputable section
set_option autoImplicit false
namespace K55

def floorGrid (d : ℕ) (x : ℝ) : ℚ := (⌊(d : ℝ) * x⌋ : ℤ) / (d : ℚ)

lemma floorGrid_mono (d : ℕ) : Monotone (floorGrid d) := by
  intro x y h
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Int.cast_le.mpr (Int.floor_mono (mul_le_mul_of_nonneg_left h (by positivity)))

lemma floorGrid_shift {d : ℕ} (hd : 0 < d) {q : ℚ} {z : ℤ} (hz : (d : ℚ) * q = z)
    (x : ℝ) : floorGrid d (x + q) = floorGrid d x + q := by
  have h : (d : ℝ) * q = z := by exact_mod_cast hz
  unfold floorGrid
  rw [mul_add,h,Int.floor_add_intCast,Int.cast_add,add_div,← hz,
    mul_div_cancel_left₀ _ (by positivity)]

lemma floorGrid_int {d : ℕ} (hd : 0 < d) (x : ℝ) (z : ℤ) :
    floorGrid d (x + z) = floorGrid d x + z := by
  have h : (d : ℚ) * z = ((d : ℤ) * z : ℤ) := by push_cast; rfl
  simpa using floorGrid_shift hd h x

variable {K E : Type*} [NormedField K] [AddCommGroup E] [Module K E]
    {P Q : SlopeOp K E} {θ : ℝ} {t : ℚ × ℚ}

namespace LogWeight

variable (w : LogWeight P Q θ t)

def rounded (x : E) : ℚ := floorGrid (t.1.den * t.2.den) (logWeight θ (w.p x))

private lemma denom_pos (t : ℚ × ℚ) : 0 < t.1.den * t.2.den :=
  Nat.mul_pos t.1.den_pos t.2.den_pos

lemma rounded_left (x : E) (hx : 0 < w.p x) :
    w.rounded (P x) = w.rounded x + t.1 := by
  unfold rounded
  rw [w.left x hx]
  apply floorGrid_shift (denom_pos t) (z := t.1.num * t.2.den)
  push_cast
  rw [mul_right_comm,Rat.den_mul_eq_num]

lemma rounded_right (x : E) (hx : 0 < w.p x) :
    w.rounded (Q x) = w.rounded x + t.2 := by
  unfold rounded
  rw [w.right x hx]
  apply floorGrid_shift (denom_pos t) (z := (t.1.den : ℤ) * t.2.num)
  push_cast
  rw [mul_assoc,Rat.den_mul_eq_num]

lemma rounded_smul (a : K) (ha : a ≠ 0) {z : ℤ} (hz : logWeight θ ‖a‖ = z)
    (x : E) (hx : 0 < w.p x) : w.rounded (a • x) = w.rounded x + z := by
  unfold rounded
  rw [w.smul,logWeight_mul θ (norm_pos_iff.mpr ha) hx,hz,add_comm (z : ℝ),
    floorGrid_int (denom_pos t)]

lemma smul_pos (a : K) (ha : a ≠ 0) (x : E) : 0 < w.p (a • x) ↔ 0 < w.p x := by
  rw [w.smul,mul_pos_iff_of_pos_left (norm_pos_iff.mpr ha)]

lemma rounded_anti (hθ : θ < 0) {x y : E} (hx : 0 < w.p x) (h : w.p x ≤ w.p y) :
    w.rounded y ≤ w.rounded x :=
  floorGrid_mono _ (logWeight_anti hθ hx h)

private lemma peq_neg (x : E) : w.p (-x) = w.p x := by
  simpa using w.smul (-1) x

private lemma triangle_at (hθ : θ < 0) {x y z : E} (h : w.p x ≤ max (w.p y) (w.p z))
    (hx : 0 < w.p x) :
    (0 < w.p y ∧ w.rounded y ≤ w.rounded x) ∨ (0 < w.p z ∧ w.rounded z ≤ w.rounded x) := by
  rcases le_max_iff.mp h with h|h
  · exact Or.inl ⟨hx.trans_le h,w.rounded_anti hθ hx h⟩
  · exact Or.inr ⟨hx.trans_le h,w.rounded_anti hθ hx h⟩

theorem rounded_triangle (hθ : θ < 0) {x y z : E} (he : x = y + z) :
    (0 < w.p x → (0 < w.p y ∧ w.rounded y ≤ w.rounded x) ∨
      (0 < w.p z ∧ w.rounded z ≤ w.rounded x)) ∧
    (0 < w.p y → (0 < w.p x ∧ w.rounded x ≤ w.rounded y) ∨
      (0 < w.p z ∧ w.rounded z ≤ w.rounded y)) ∧
    (0 < w.p z → (0 < w.p x ∧ w.rounded x ≤ w.rounded z) ∨
      (0 < w.p y ∧ w.rounded y ≤ w.rounded z)) := by
  refine ⟨w.triangle_at hθ ?_,w.triangle_at hθ ?_,w.triangle_at hθ ?_⟩
  · rw [he]
    exact w.add_le _ _
  · simpa only [he,add_neg_cancel_right,w.peq_neg] using w.add_le x (-z)
  · have h := w.add_le x (-y)
    rw [show x + -y = z by rw [he]; abel,w.peq_neg] at h
    exact h

end LogWeight
end K55
