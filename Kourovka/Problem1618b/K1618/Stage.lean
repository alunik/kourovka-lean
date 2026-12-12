import K1618.Defs
noncomputable section
namespace K1618.Stage
variable {Q A : Type} [Group Q] [AddCommGroup A] (S : Stage Q A)
@[simp] theorem hd_one : S.hd 1 = 0 := by simp [hd, S.coord_one]
theorem hd_mul (q r : Q) : S.hd (q*r) = S.hd q + S.act (S.drop q) (S.hd r) :=
  S.mul_zero q r
@[simp] theorem hd_base (a : A) : S.hd (S.base a) = a := by simp [hd, base]
@[simp] theorem hd_up (q : Q) : S.hd (S.up q) = 0 := S.up_zero q
@[simp] theorem drop_up (q : Q) : S.drop (S.up q) = q := by
  apply S.coord.injective
  ext i
  rw [S.drop_apply, S.up_succ]
@[simp] theorem drop_base (a : A) : S.drop (S.base a) = 1 := by
  apply S.coord.injective
  ext i
  simp [S.drop_apply, base, S.coord_one]
theorem hd_ext {q r : Q} (h : S.hd q = S.hd r) (d : S.drop q = S.drop r) : q = r := by
  apply S.coord.injective
  ext i
  cases i with
  | zero => exact h
  | succ i => rw [← S.drop_apply, ← S.drop_apply, d]
@[simp] theorem base_zero : S.base 0 = 1 := S.hd_ext (by simp) (by simp)
theorem base_add (a b : A) : S.base (a+b) = S.base a * S.base b :=
  S.hd_ext (by simp [S.hd_mul, S.act_one]) (by simp)
theorem base_neg (a : A) : S.base (-a) = (S.base a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← S.base_add, neg_add_cancel, S.base_zero]
theorem split (q : Q) : S.base (S.hd q) * S.up (S.drop q) = q :=
  S.hd_ext (by simp [S.hd_mul]) (by simp)
theorem up_base_conj (q : Q) (a : A) :
    S.up q * S.base a * (S.up q)⁻¹ = S.base (S.act q a) := by
  rw [mul_inv_eq_iff_eq_mul]
  exact S.hd_ext (by simp [S.hd_mul]) (by simp)
theorem letter_zero : S.letter 0 = S.base S.seed := rfl
theorem up_letter (i : ℕ) : S.up (S.letter i) = S.letter (i+1) := by
  apply S.coord.injective
  ext j
  cases j with
  | zero => simp [S.up_zero, letter]
  | succ j => simp [S.up_succ, letter, Finsupp.single_apply]
end K1618.Stage
