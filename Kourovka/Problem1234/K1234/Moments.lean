import K1234.Counting
import K1234.Surface

noncomputable section
namespace Kazarin
open scoped Classical

variable {G : Type} [Group G] [Fintype G] [Fintype (Irr G)]

/-- The normalized Frobenius surface formula with the regular character
identity isolated for substitution. -/
theorem surface_moment
    (hr : ∀ x : G, ∑ χ : Irr G, (deg χ : ℂ) * χ.val x =
      if x = 1 then (Fintype.card G : ℂ) else 0) (n : ℕ) :
    (Fintype.card G : ℝ) * moment G n =
      ∑ χ : Irr G, (deg χ : ℝ)^2 * (((deg χ : ℝ)^2)⁻¹)^n := by
  apply Complex.ofReal_injective
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := G)).ne'
  simp only [moment, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sum, Complex.ofReal_pow, apply_ite Complex.ofReal, Complex.ofReal_one,
    Complex.ofReal_zero]
  rw [mul_left_comm, Finset.mul_sum]
  have h (x : G) : (Fintype.card G : ℂ) * (if x = 1 then (1 : ℂ) else 0) =
      ∑ χ : Irr G, (deg χ : ℂ) * χ.val x := by
    rw [hr]; split <;> simp
  simp_rw [h]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ _
  rw [← Finset.mul_sum, irr_surface, pow_mul, div_pow, inv_pow, inv_pow, inv_pow]
  field_simp

theorem evaluate_rows
    (hr : ∀ x : G, ∑ χ : Irr G, (deg χ : ℂ) * χ.val x =
      if x = 1 then (Fintype.card G : ℂ) else 0)
    {q : ℕ} (p : Fin q → ℚ) (hp : Fits q p)
    (hd : ∀ χ : Irr G, 1 ≤ deg χ ∧ deg χ ≤ q) :
    (Fintype.card G : ℝ) * (∑ g : Fin q, (p g : ℝ) * moment G g.val) =
      ∑ χ : Irr G, (deg χ : ℝ)^3 := by
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm (Fintype.card G : ℝ) (_ : ℝ) (moment G _), surface_moment hr,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro χ _
  simp_rw [mul_left_comm (_ : ℝ) ((deg χ : ℝ)^2) (_ : ℝ)]
  rw [← Finset.mul_sum, hp _ (hd χ).1 (hd χ).2]
  ring

end Kazarin
