import K345.PathsT

namespace K345
open Matrix

variable {n : ℕ} {S : Subgroup (MU n)} {X : Mat n}

private theorem combine_increments {Y : Mat n}
    (hx : ∃ x ∈ S, x.val = 1 + X) (hy : ∃ y ∈ S, y.val = 1 + Y)
    (hxy : X * Y = 0) : ∃ z ∈ S, z.val = 1 + (X + Y) := by
  obtain ⟨x,hx,hx'⟩ := hx
  obtain ⟨y,hy,hy'⟩ := hy
  refine ⟨x*y, S.mul_mem hx hy, ?_⟩
  rw [Units.val_mul, hx', hy', add_mul, one_mul, mul_add, mul_one, hxy]
  abel

private theorem row_zero_mul (hX : Strict X) {i k : Fin n} (hki : k ≤ i) (j l : Fin n) :
    single i j (X i j) * single k l (X k l) = 0 := by
  by_cases h : i < j
  · exact single_mul_single_of_ne _ _ _ _ (lt_of_le_of_lt hki h).ne' _
  · rw [hX i j (le_of_not_gt h), single_zero, zero_mul]

private theorem decompose_row (hX : Strict X) (hT : ∀ i j, i < j → HasT S i j (X i j))
    (i : Fin n) (t : Finset (Fin n)) :
    ∃ x ∈ S, x.val = 1 + ∑ j ∈ t, single i j (X i j) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨1, S.one_mem, by simp⟩
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj]
    have h : HasT S i j (X i j) := by
      by_cases hij : i < j
      · exact hT i j hij
      · rw [hX i j (le_of_not_gt hij)]
        exact hasT_zero _ _ _
    refine combine_increments h ih ?_
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun l _ => row_zero_mul hX le_rfl j l

/-- Decreasing row order eliminates all cross terms in the product. -/
theorem decompose (hX : Strict X) (hT : ∀ i j, i < j → HasT S i j (X i j)) :
    ∃ x ∈ S, x.val = 1 + X := by
  have rows (t : Finset (Fin n)) :
      ∃ x ∈ S, x.val = 1 + ∑ i ∈ t, ∑ j, single i j (X i j) := by
    induction t using Finset.induction_on_max with
    | empty => exact ⟨1, S.one_mem, by simp⟩
    | insert i t hi ih =>
      rw [Finset.sum_insert (show i ∉ t from fun h => lt_irrefl _ (hi i h))]
      refine combine_increments (decompose_row hX hT i Finset.univ) ih ?_
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun l _ => row_zero_mul hX (hi k hk).le j l
  rw [matrix_eq_sum_single X]
  exact rows Finset.univ

end K345
