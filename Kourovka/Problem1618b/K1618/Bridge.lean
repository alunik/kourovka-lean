import K1618.SeqZ
import K1618.ShiftSpec

/-! The zero layer and the quotient that reads the strictly positive tail. -/
noncomputable section
namespace K1618.Seq
variable {Q A B : Type} [Group Q] [AddCommGroup A] [AddCommGroup B]
  {S : Stage Q A} (E : Step S B)

private theorem above (b : B) (j : ℤ) (hj : 0 < j) :
    tail E j (single E 0 b) = 1 := by
  apply S.coord.injective
  ext k
  rw [tail_apply, single_val, Finsupp.single_eq_of_ne (by omega), map_zero, S.coord_one]
  rfl

private theorem dead (b : B) (hb : E.f b = 0) (j : ℤ) :
    tail E j (single E 0 b) = 1 := by
  apply S.coord.injective
  ext k
  rw [tail_apply, single_val, Finsupp.single_apply, S.coord_one]
  split <;> simp [hb]

private theorem single_add_zero (x y : B) :
    single E (0:ℤ) (x+y) = single E 0 x * single E 0 y := by
  ext i
  rw [mul_apply]
  by_cases h : i = 0
  · subst i
    simp [above E x 1 (by decide), E.act_one]
  · simp [Finsupp.single_eq_of_ne h]

private theorem positive_letter (i : ℕ) :
    tail E (1:ℤ) (single E (i+1 : ℤ) E.v) = S.letter i := by
  apply S.coord.injective
  ext k
  rw [tail_apply, single_val, Stage.letter, Equiv.apply_symm_apply,
      Finsupp.single_apply, Finsupp.single_apply]
  by_cases h : i = k
  · rw [ite_eq_left (by omega), ite_eq_left h, E.fv]
  · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]

private theorem move_kernel (w : Seq E ℤ) (b : B) (hb : E.f b = 0) :
    w * single E 0 b * w⁻¹ = single E 0 (E.act (tail E 1 w) b) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i
  rw [mul_apply, mul_apply, dead E _ (by rw [E.equiv, hb, map_zero]), E.act_one]
  by_cases h : i = 0
  · subst i
    simp [add_comm]
  · simp [Finsupp.single_eq_of_ne h]

private theorem move_seed :
    single E (1:ℤ) E.v * single E 0 E.v * (single E 1 E.v)⁻¹ =
      single E 0 (E.act (S.base S.seed) E.v) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i
  rw [mul_apply, mul_apply]
  by_cases h : i = 0
  · subst i
    have h0 : tail E (1:ℤ) (single E 1 E.v) = S.base S.seed := by
      simpa [Stage.letter, Stage.base] using positive_letter E 0
    simp [h0]
  · by_cases h1 : i = 1
    · subst i
      rw [above E _ _ (by norm_num), E.act_one]
      simp
    · simp [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne h1]

def spec [LinearOrder B] (hne : E.v ≠ 0) : ShiftSpec E (Seq E ℤ) where
  δ := shift E 1
  mono := (shift_strictMono E 1).monotone
  v := single E 0
  q := tail E 1
  v_add := single_add_zero E
  v_nonzero := by
    intro h
    have e := congrArg (fun a : Seq E ℤ => a.val 0) h
    exact hne (by simpa using e)
  q_v := above E _ 1 (by decide)
  q_shift := by
    intro i
    rw [shift_pow, shift_single, zero_add, Nat.cast_succ]
    exact positive_letter E i
  conj_seed := by rw [shift_single, zero_add]; exact move_seed E
  conj_ker := move_kernel E
end K1618.Seq
