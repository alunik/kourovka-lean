import K937.Base
namespace K937.DV
variable (F : DV) {x y : F.K} {i j : ℤ}

@[simp] theorem twice (x : F.K) : x + x = 0 := by
  rw [← two_mul, show (2 : F.K) = 0 by simpa using CharP.cast_eq_zero F.K 2, zero_mul]

@[simp] theorem neg (x : F.K) : -x = x := neg_eq_of_add_eq_zero_right (F.twice x)

@[simp] theorem one : F.v 1 = 0 := by
  have h := F.mul (x:=1) (y:=1) one_ne_zero one_ne_zero
  rw [one_mul] at h
  omega

theorem inv (hx : x ≠ 0) : F.v x⁻¹ = - F.v x := by
  have h := F.mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, F.one] at h
  omega

theorem pow (hx : x ≠ 0) (n : ℕ) : F.v (x^n) = n * F.v x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, F.mul (pow_ne_zero n hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

theorem zpow (hx : x ≠ 0) (n : ℤ) : F.v (x^n) = n * F.v x := by
  cases n with
  | ofNat n => simpa using F.pow hx n
  | negSucc n => rw [zpow_negSucc, F.inv (pow_ne_zero _ hx), F.pow hx, show Int.negSucc n = -((n+1 : ℕ) : ℤ) by rfl, neg_mul]

theorem ge_zero (i : ℤ) : F.Ge 0 i := Or.inl rfl
theorem ge_self (x : F.K) : F.Ge x (F.v x) := Or.inr le_rfl
theorem ge_mono (hx : F.Ge x i) (h : j ≤ i) : F.Ge x j := Or.imp_right (h.trans ·) hx
theorem ge_add (hx : F.Ge x i) (hy : F.Ge y i) : F.Ge (x+y) i := F.add hx hy
theorem ge_sub (hx : F.Ge x i) (hy : F.Ge y i) : F.Ge (x-y) i := by
  rw [sub_eq_add_neg, F.neg]; exact F.add hx hy
theorem ge_mul (hx : F.Ge x i) (hy : F.Ge y j) : F.Ge (x*y) (i+j) := by
  by_cases h : x = 0
  · simp [h, ge_zero]
  by_cases k : y = 0
  · simp [k, ge_zero]
  exact Or.inr (by rw [F.mul h k]; exact add_le_add (Or.resolve_left hx h) (Or.resolve_left hy k))

theorem ge_sum {ι : Type*} (s : Finset ι) (f : ι → F.K) (h : ∀ x ∈ s, F.Ge (f x) i) :
    F.Ge (∑ x ∈ s, f x) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using F.ge_zero i
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact F.ge_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem val_add (hx : x ≠ 0) (hy : F.Ge y (F.v x + 1)) :
    x+y ≠ 0 ∧ F.v (x+y) = F.v x := by
  have hn : ¬F.Ge (x+y) (F.v x + 1) := by
    intro h
    have hh := F.ge_sub h hy
    rw [add_sub_cancel_right] at hh
    exact (not_le.mpr (lt_add_one (F.v x))) (Or.resolve_left hh hx)
  have ne : x+y ≠ 0 := fun h => hn (Or.inl h)
  have lo := Or.resolve_left (F.ge_add (F.ge_self x) (F.ge_mono hy (by omega))) ne
  exact ⟨ne, le_antisymm (by have : ¬F.v x + 1 ≤ F.v (x+y) := fun h => hn (Or.inr h); omega) lo⟩

end K937.DV
