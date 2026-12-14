import K1234.Moments
import K1234.Errors
import K1234.Fourier
import K1234.Interpolation
import K1234.Bound

noncomputable section
namespace Kazarin
open scoped Classical

variable {G Q : Type} [Group G] [Group Q] [Fintype G] [Fintype Q]

theorem row_moment (π : G →* Q) [IsMulCommutative π.ker] (s : Q → G)
    (hs : Function.RightInverse s π) (n : ℕ) : row π.ker s n = moment G n :=
  (lift_count π s hs n (errors π.ker n)).symm

/-- The weights and the kernel data recover the normalized cubic sum exactly. -/
theorem score_exact (π : G →* Q) [IsMulCommutative π.ker] (s : Q → G)
    (hs : Function.RightInverse s π)
    (p : Fin (Fintype.card Q) → ℚ) (hp : Fits (Fintype.card Q) p) :
    (Fintype.card G : ℝ) * score π.ker s p = ∑ χ : Irr G, (deg χ : ℝ)^3 := by
  unfold score
  simp_rw [row_moment π s hs]
  exact evaluate_rows regular p hp (degree_bounds π s hs)

/-- One table of rational weights for each finite quotient, valid for every
finite extension with abelian kernel and every set of representatives. -/
theorem kourovka_12_34 : Classification := by
  intro Q _ _
  obtain ⟨p,hp⟩ := interpolate (Fintype.card Q)
  refine ⟨p,hp,?_⟩
  intro G _ _ π _ s hs
  unfold Good
  rw [finsum_eq_sum_of_fintype, ← score_exact π s hs p hp,
    mul_le_mul_iff_right₀ (show (0 : ℝ) < Fintype.card G by positivity)]

end Kazarin
