import K345.Defs

namespace K345.Squares
open Matrix
variable {n : ℕ} {X Y : Mat n} {k : ℕ}

/-- A gap of k means that the first possibly nonzero diagonal is number k. -/
def Gap (k : ℕ) (X : Mat n) : Prop :=
  ∀ i j : Fin n, j.val < i.val + k → X i j = 0

theorem Gap.add (h : Gap k X) (h' : Gap k Y) : Gap k (X+Y) := by
  intro i j hij
  rw [Matrix.add_apply, h i j hij, h' i j hij, add_zero]

theorem Gap.neg (h : Gap k X) : Gap k (-X) := by
  intro i j hij
  rw [Matrix.neg_apply, h i j hij, neg_zero]

theorem Gap.lmul (h : Gap k X) (h' : Strict Y) : Gap (k+1) (Y*X) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases hit : t ≤ i
  · rw [h' i t hit, zero_mul]
  · rw [h t j (by omega), mul_zero]

theorem Gap.rmul (h : Gap k X) (h' : Strict Y) : Gap (k+1) (X*Y) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases hjt : j ≤ t
  · rw [h' t j hjt, mul_zero]
  · rw [h i t (by omega), zero_mul]

theorem Gap.eq_zero (h : Gap n X) : X = 0 := by
  ext i j
  exact h i j (by omega)

/-- Picard iteration for Y+Y²=Z, inside strictly upper integral matrices. -/
def iterateRoot (Z : Mat n) : ℕ → Mat n
  | 0 => 0
  | r+1 => Z - iterateRoot Z r * iterateRoot Z r

theorem iter_mem (J : Mat n → Prop) (h0 : J 0)
    (hsub : ∀ {X Y}, J X → J Y → J (X-Y)) (hmul : ∀ {X Y}, J X → J Y → J (X*Y))
    {Z} (hZ : J Z) (r : ℕ) : J (iterateRoot Z r) := by
  induction r with
  | zero => exact h0
  | succ r ih => exact hsub hZ (hmul ih ih)

theorem step_gap (Z : Mat n) (hX : Strict X) (hY : Strict Y) (h : Gap k (X-Y)) :
    Gap (k+1) ((Z-X*X) - (Z-Y*Y)) := by
  rw [show (Z-X*X) - (Z-Y*Y) = -(X * (X-Y) + (X-Y)*Y) by noncomm_ring]
  exact ((h.lmul hX).add (h.rmul hY)).neg

theorem iter_gap {Z : Mat n} (h : ∀ r, Strict (iterateRoot Z r)) (r : ℕ) :
    Gap r (iterateRoot Z (r+1) - iterateRoot Z r) := by
  induction r with
  | zero =>
      intro i j hij
      rw [Matrix.sub_apply, h 1 i j (by omega), h 0 i j (by omega), sub_zero]
  | succ r ih =>
      exact step_gap Z (h (r+1)) (h r) ih

theorem solve_y_add_sq (J : Mat n → Prop) (h0 : J 0)
    (hsub : ∀ {X Y}, J X → J Y → J (X-Y)) (hmul : ∀ {X Y}, J X → J Y → J (X*Y))
    (hstrict : ∀ {X}, J X → Strict X) {Z} (hZ : J Z) :
    ∃ Y, J Y ∧ Y + Y * Y = Z := by
  have h := iter_mem J h0 hsub hmul hZ
  have hs := iter_gap (Z := Z) (fun r => hstrict (h r)) n
  have he := sub_eq_zero.mp hs.eq_zero
  rw [iterateRoot] at he
  refine ⟨iterateRoot Z n, h n, ?_⟩
  exact (sub_eq_iff_eq_add.mp he).symm

end K345.Squares
