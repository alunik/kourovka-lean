import Kourovka1489.HallArithmetic

/-!
The arithmetic step in Hall's induction through a central subgroup of order `p`.
The residue calculation and the lower bound for a nonnegative abundance are separate.
-/

namespace Kourovka1489.Hall

def period (p : ℕ) := (p^2 - 1) * (p - 1)

variable {p m K L s : ℕ}

theorem count_eq_add_period (p m a : ℕ) :
    count p m a = count p m 0 + a * period p := by
  simp [count, HallCount, period, mul_assoc]

theorem count_modEq (p m a : ℕ) : count p m a ≡ count p m 0 [MOD period p] := by
  rw [count_eq_add_period p m a]
  exact Nat.add_mul_modulus_modEq_iff.mpr .rfl

theorem period_coprime (hp : 2 ≤ p) : Nat.Coprime (period p) p := by
  have hq : 1 ≤ p^2 := by have := Nat.pow_le_pow_left hp 2; omega
  have h : period p + p^2 = p * (p^2 - 1) + 1 := by
    calc
      _ = (p^2 - 1) * (p - 1 + 1) + 1 := by
        rw [period, mul_add, mul_one, add_assoc, Nat.sub_add_cancel hq]
      _ = _ := by rw [Nat.sub_add_cancel (show 1 ≤ p by omega), mul_comm]
  have hmod : period p ≡ 1 [MOD p] := by
    apply Nat.ModEq.add_right_cancel' (p^2)
    rw [h, pow_two]
    exact Nat.ModEq.modulus_mul_add.trans (Nat.modEq_add_modulus_mul_iff.mpr .rfl)
  rw [Nat.coprime_iff_gcd_eq_one]
  simpa using hmod.gcd_eq

/-- The multiplier of the period is `m/2` for even `m` and `m/2+1` for odd `m`. -/
theorem count_step_identity (hp : 2 ≤ p) :
    p * count p (m+1) 0 =
      count p m 0 + (p^2 - 1) + ((m+1)/2) * period p := by
  have hmul (r : ℕ) : p * (r * (p^2 - 1)) = r * (p^2 - 1) + r * period p := by
    calc
      _ = (p - 1 + 1) * (r * (p^2 - 1)) := by
        rw [Nat.sub_add_cancel (show 1 ≤ p by omega)]
      _ = _ := by unfold period; ring
  unfold count HallCount
  simp only [zero_mul, add_zero]
  rw [mul_add, hmul]
  rcases show m % 2 = 0 ∨ m % 2 = 1 by omega with he | he
  · rw [show (m+1)/2 = m/2 by omega, show (m+1)%2 = 1 by omega, he, pow_one,
      pow_zero, ← pow_two]
    have := Nat.pow_le_pow_left hp 2
    omega
  · rw [show (m+1)/2 = m/2+1 by omega, show (m+1)%2 = 0 by omega, he, pow_zero,
      pow_one, mul_one]
    ring

/-- Lift the Hall residue from the quotient using the weighted count of split classes. -/
theorem modEq_succ (hp : p.Prime) (heq : p*K = L + (p^2 - 1)*s)
    (hs : s ≡ 1 [MOD p - 1]) (hL : L ≡ count p m 0 [MOD period p]) :
    K ≡ count p (m+1) 0 [MOD period p] := by
  apply Nat.ModEq.cancel_left_of_coprime (period_coprime hp.two_le).gcd_eq_one
  rw [heq, count_step_identity hp.two_le, Nat.modEq_add_mul_modulus_iff]
  have h := hs.mul_left' (p^2 - 1)
  rw [mul_one] at h
  exact hL.add h

/-- Strict growth beyond the previous baseline rules out a negative abundance. -/
theorem exists_count_succ_of_lt (hp : p.Prime)
    (hK : K ≡ count p (m+1) 0 [MOD period p]) (hbound : count p m 0 < K) :
    ∃ a, K = count p (m+1) a := by
  have hperiod : p^2 - 1 ≤ period p :=
    Nat.le_mul_of_pos_right _ (show 0 < p-1 by have := hp.two_le; omega)
  have hle : count p (m+1) 0 ≤ K := by
    apply hK.symm.le_of_lt_add
    have := one_le (m := m) (a := 0) hp.two_le
    omega
  obtain ⟨a, ha⟩ := (Nat.modEq_iff_exists_eq_add hle).mp hK.symm
  exact ⟨a, by rw [count_eq_add_period p (m+1) a, mul_comm a, ← ha]⟩

theorem exists_count_succ (hp : p.Prime)
    (hK : K ≡ count p (m+1) 0 [MOD period p]) (hbound : count p m 0 + p - 1 ≤ K) :
    ∃ a, K = count p (m+1) a :=
  exists_count_succ_of_lt hp hK (by have := hp.two_le; omega)

theorem exists_count_succ_of_add_le (hp : p.Prime)
    (hK : K ≡ count p (m+1) 0 [MOD period p]) (hbound : count p m 0 + p ≤ K + 1) :
    ∃ a, K = count p (m+1) a :=
  exists_count_succ_of_lt hp hK (by have := hp.two_le; omega)

end Kourovka1489.Hall
