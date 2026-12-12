import K2085.Basic

set_option autoImplicit false
noncomputable section
namespace K2085
variable {α : Type}

private theorem commuting_words_powers (x y : Word α)
    (hx : 0 < x.length) (hy : 0 < y.length) (he : x ++ y = y ++ x) :
    ∃ (a : FreeGroup α) (m n : ℕ), 0 < m ∧ 0 < n ∧
      FreeGroup.mk x = a ^ m ∧ FreeGroup.mk y = a ^ n := by
  rcases List.append_eq_append_iff.mp he with ⟨z, hz, hz'⟩ | ⟨z, hz, hz'⟩
  · by_cases h : z = []
    · simp only [h, List.append_nil] at hz
      exact ⟨_, 1, 1, Nat.zero_lt_one, Nat.zero_lt_one, (pow_one _).symm, by rw [hz, pow_one]⟩
    have hp : 0 < z.length := List.length_pos_iff.mpr h
    obtain ⟨a, m, n, hm, hn, ex, ez⟩ :=
      commuting_words_powers x z hx hp (hz.symm.trans hz')
    refine ⟨a, m, m+n, hm, by omega, ex, ?_⟩
    rw [hz, ← FreeGroup.mul_mk, ex, ez, pow_add]
  · by_cases h : z = []
    · simp only [h, List.append_nil] at hz
      exact ⟨_, 1, 1, Nat.zero_lt_one, Nat.zero_lt_one, (pow_one _).symm, by rw [hz, pow_one]⟩
    have hp : 0 < z.length := List.length_pos_iff.mpr h
    obtain ⟨a, m, n, hm, hn, ey, ez⟩ :=
      commuting_words_powers y z hy hp (hz.symm.trans hz')
    refine ⟨a, m+n, m, by omega, hm, ?_, ey⟩
    rw [hz, ← FreeGroup.mul_mk, ey, ez, pow_add]
termination_by x.length + y.length
decreasing_by all_goals rw [hz, List.length_append]; omega

theorem rootFree_shift {w : Word α} (hroot : RootFree (FreeGroup.mk w))
    (j : Phase w) (hj : 0 < j.val) : w.drop j.val ++ w.take j.val ≠ w := by
  intro he
  have e := List.take_append_drop j.val w
  obtain ⟨a, m, n, hm, hn, ex, ey⟩ :=
    commuting_words_powers (w.take j.val) (w.drop j.val)
      (by rw [List.length_take]; omega) (by rw [List.length_drop]; omega) (e.trans he.symm)
  apply hroot a (m+n) (by omega)
  rw [pow_add, ← ex, ← ey, FreeGroup.mul_mk, e]
end K2085
