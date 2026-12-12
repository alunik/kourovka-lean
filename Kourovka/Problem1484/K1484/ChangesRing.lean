import K1484.Data

/-! Coordinates of the changes in §§3–4. Everything acts on the left. -/
namespace K1484.Changes

variable {R : Type} [Ring R] {H : Subgroup Rˣ}

def L (A B : H) (d e : R) : R := -((1 + valR B) * d + (1 + valR A) * e)

private theorem factor {A B : H} (ha : valR A * valR B = -(valR B * valR A)) :
    (1 + valR B) * (1 - valR A) + (1 + valR A) * (1 - valR B) =
    (1 : R) + 1 := by
  calc
    _ = 1 + 1 - (valR A * valR B + valR B * valR A) := by noncomm_ring
    _ = _ := by rw [ha, neg_add_cancel, sub_zero]

variable [CharP R 3]

private theorem two_eq_neg : (1 : R) + 1 = -1 := by
  apply eq_neg_of_add_eq_zero_left
  have h : ((3 : ℕ) : R) = 0 := CharP.cast_eq_zero R 3
  simpa only [Nat.cast_succ, Nat.cast_zero, zero_add] using h

private theorem expand {A B : H} (ha : valR A * valR B = -(valR B * valR A)) (t : R) :
    (1 + valR B) * ((1 - valR A) * t) +
      (1 + valR A) * ((1 - valR B) * t) = -t := by
  rw [← mul_assoc, ← mul_assoc, ← add_mul, factor ha, two_eq_neg, neg_one_mul]

theorem decoded_rel {A B : H} (ha : valR A * valR B = -(valR B * valR A)) (d e : R) :
    (1 + valR B) * (d - (1 - valR A) * L A B d e) +
      (1 + valR A) * (e - (1 - valR B) * L A B d e) = 0 := by
  rw [mul_sub, mul_sub, sub_add_sub_comm, expand ha, L, neg_neg, sub_self]

theorem recover {A B : H} {p q : R} (ha : valR A * valR B = -(valR B * valR A))
    (hr : (1 + valR B) * p + (1 + valR A) * q = 0) (t : R) :
    L A B (p + (1 - valR A) * t) (q + (1 - valR B) * t) = t := by
  rw [L, mul_add, mul_add, add_add_add_comm, hr, zero_add, expand ha, neg_neg]

variable [IsDomain R]

theorem scale_ne_zero {A B : H} (ha : valR A * valR B = -(valR B * valR A)) :
    1 - valR A ^ 2 ≠ 0 := by
  intro h
  have vanish : (valR A - 1) * (valR A + 1) = 0 := by
    calc
      _ = -(1 - valR A ^ 2) := by noncomm_ring
      _ = 0 := by rw [h, neg_zero]
  have hc : valR A * valR B = valR B * valR A := by
    rcases mul_eq_zero.mp vanish with h1 | h1
    · rw [sub_eq_zero.mp h1, one_mul, mul_one]
    · rw [eq_neg_of_add_eq_zero_left h1, neg_one_mul, mul_neg_one]
  have hn : valR B * valR A ≠ 0 := mul_ne_zero B.val.ne_zero A.val.ne_zero
  apply hn
  have h₂ : ((1 : R) + 1) * (valR B * valR A) = 0 := by
    rw [add_mul, one_mul]
    exact eq_neg_iff_add_eq_zero.mp (hc.symm.trans ha)
  rwa [two_eq_neg, neg_one_mul, neg_eq_zero] at h₂

end K1484.Changes
