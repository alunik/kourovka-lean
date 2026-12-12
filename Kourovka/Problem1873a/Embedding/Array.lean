import Mathlib.Data.Int.Init
import Mathlib.Logic.Function.Iterate

/-! Mixed forward differences that select one residue class of columns. -/

namespace Embedding1873

def dx (m : ℕ) (v : ℤ × ℤ → ℤ) : ℤ × ℤ → ℤ :=
  fun p => v (p.1 + (m : ℤ), p.2) - v p

def dy (v : ℤ × ℤ → ℤ) : ℤ × ℤ → ℤ :=
  fun p => v (p.1, p.2 + 1) - v p

private def diff (f : ℤ → ℤ) (z : ℤ) : ℤ := f (z + 1) - f z

/-- Discrete antiderivative with value zero at zero, on the whole integer line. -/
private def primitive (f : ℤ → ℤ) (z : ℤ) : ℤ :=
  Int.inductionOn' (motive := fun _ => ℤ) z 0 0
    (fun k _ a => a + f k) (fun k _ a => a - f (k - 1))

private theorem diff_primitive (f : ℤ → ℤ) : diff (primitive f) = f := by
  funext z
  unfold diff
  by_cases h : 0 ≤ z
  · unfold primitive
    rw [Int.inductionOn'_add_one h]
    omega
  · have hz : z + 1 ≤ 0 := by omega
    have step : primitive f (z + 1 - 1) = primitive f (z + 1) - f (z + 1 - 1) := by
      unfold primitive
      rw [Int.inductionOn'_sub_one hz]
    rw [show z + 1 - 1 = z by omega] at step
    omega

/-- The binomial sequences, characterized by their initial values and differences. -/
private def coeff : ℕ → ℤ → ℤ
  | 0 => fun _ => 1
  | k + 1 => primitive (coeff k)

private theorem diff_exact (k : ℕ) : diff^[k] (coeff k) = fun _ => 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, coeff, diff_primitive, ih]

private theorem diff_excess (k n : ℕ) (h : k < n) : diff^[n] (coeff k) = fun _ => 0 := by
  rw [show n = (n - (k + 1)) + (k + 1) by omega, Function.iterate_add_apply,
    Function.iterate_succ_apply', diff_exact]
  exact Function.iterate_fixed (show diff (fun _ => 0) = (fun _ => 0) by rfl) _

/-- Separate the variables on each residue, using the quotient as horizontal coordinate. -/
private def grid (m : ℕ) (f g : ℕ → ℤ → ℤ) (p : ℤ × ℤ) : ℤ :=
  let r := (p.1 % (m : ℤ)).toNat
  f r (p.1 / (m : ℤ)) * g r p.2

private theorem dx_grid (m : ℕ) (hm : 0 < m) (f g : ℕ → ℤ → ℤ) (n : ℕ) :
    (dx m)^[n] (grid m f g) = grid m (fun r => diff^[n] (f r)) g := by
  have step (x : ℤ) : (x + (m : ℤ)) / (m : ℤ) = x / (m : ℤ) + 1 := by
    simpa only [Int.one_mul] using
      Int.add_mul_ediv_right x 1 (show (m : ℤ) ≠ 0 by omega)
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext p
    simp only [dx, grid, step, Int.add_emod_right, Function.iterate_succ_apply', diff, Int.sub_mul]

private theorem dy_grid (m : ℕ) (f g : ℕ → ℤ → ℤ) (n : ℕ) :
    dy^[n] (grid m f g) = grid m f (fun r => diff^[n] (g r)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext p
    simp only [dy, grid, Function.iterate_succ_apply', diff, Int.mul_sub]

theorem arrays (m : ℕ) (hm : 0 < m) :
    ∃ u : ℤ × ℤ → ℤ, ∀ i : ℕ, i < m → ∀ p : ℤ × ℤ,
      (dy^[m-1-i]) ((dx m)^[i+1] u) p = if p.1 % (m : ℤ) = (i : ℤ) then 1 else 0 := by
  refine ⟨grid m (fun r => coeff (r+1)) (fun r => coeff (m-1-r)), ?_⟩
  intro i hi p
  rw [dx_grid m hm, dy_grid]
  dsimp only [grid]
  split
  next he =>
    rw [he, Int.toNat_natCast, diff_exact, diff_exact, Int.one_mul]
  next hne =>
    have hpos := Int.emod_nonneg p.1 (show (m : ℤ) ≠ 0 by omega)
    have hlt := Int.emod_lt_of_pos p.1 (show 0 < (m : ℤ) by omega)
    by_cases hr : (p.1 % (m : ℤ)).toNat < i
    · rw [diff_excess _ (i+1) (by omega), Int.zero_mul]
    · rw [diff_excess _ (m-1-i) (by omega), Int.mul_zero]

end Embedding1873
