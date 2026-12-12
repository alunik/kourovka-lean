import Kourovka1489.Statement

/-!
Numerical portion of the argument comparing Hall's formula at two central quotients.
The only lower bound on the increase in the number of classes used here is
the contribution from elements of the central kernel.
-/
namespace Kourovka1489
namespace Hall

def count (p m a : ℕ) := HallCount p (m/2) (m%2) a

variable {p m n a b d : ℕ}

theorem count_eq (he : n ≤ 1) : count p (2*m+n) a = HallCount p m n a := by
  unfold count
  rw [show (2*m+n)/2 = m by omega, show (2*m+n)%2 = n by omega]

theorem two (hp : 2 ≤ p) : count p (m+2) a + 1 = count p m a + p^2 := by
  unfold count HallCount
  rw [show (m+2)/2 = m/2 + 1 by omega, show (m+2)%2 = m%2 by omega, add_mul, one_mul]
  have := Nat.pow_le_pow_left hp 2
  omega

theorem one_even (_hp : 2 ≤ p) (he : m % 2 = 0) :
    count p (m+1) a + 1 = count p m a + p := by
  unfold count HallCount
  rw [show (m+1)/2 = m/2 by omega, show (m+1)%2 = 1 by omega, he, pow_zero, pow_one]
  omega

theorem one_odd (hp : 2 ≤ p) (he : m % 2 = 1) :
    count p (m+1) a + p = count p m a + p^2 := by
  unfold count HallCount
  rw [show (m+1)/2 = m/2+1 by omega, show (m+1)%2 = 0 by omega, he, pow_zero, pow_one,
    add_mul, one_mul]
  have := Nat.pow_le_pow_left hp 2
  omega

theorem one_le (hp : 2 ≤ p) : count p (m+1) a + 1 ≤ count p m a + p^2 := by
  have hp2 : p ≤ p^2 := by nlinarith
  rcases show m % 2 = 0 ∨ m % 2 = 1 by omega with he|he
  · have := one_even (a:=a) hp he
    omega
  · have := one_odd (a:=a) hp he
    omega

theorem strict_growth (hp : 2 ≤ p) (hd : 3 ≤ d) :
    count p (m+d) a + 1 < count p m a + p^d := by
  induction d, hd using Nat.le_induction with
  | base =>
    have htwo := two (m:=m) (a:=a) hp
    have hone := one_le (m:=m+2) (a:=a) hp
    change count p (m+3) a + 1 ≤ _ at hone
    have hpow : 2 * p^2 ≤ p^3 := by
      rw [pow_succ p 2, mul_comm 2]
      exact Nat.mul_le_mul_left _ hp
    omega
  | succ d hd ih =>
    have hstep := one_le (m:=m+d) (a:=a) hp
    rw [Nat.add_assoc] at hstep
    have hh : p^2 ≤ p^d := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow : p^d * 2 ≤ p^(d+1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hp
    omega

theorem abundant_succ (hp : 2 ≤ p) (hab : b < a) :
    count p m b + p^2 ≤ count p m a + 1 := by
  have hp2 : 1 ≤ p^2 := by nlinarith
  have ht : b * (p^2 - 1) * (p-1) + (p^2 - 1) ≤ a * (p^2 - 1) * (p-1) := by
    have h := Nat.mul_le_mul_right (p-1) (Nat.mul_le_mul_right (p^2-1) hab)
    change (b+1)*(p^2-1)*(p-1) ≤ _ at h
    rw [add_mul, one_mul, add_mul] at h
    have hh := Nat.mul_le_mul_left (p^2-1) (show 1 ≤ p-1 by omega)
    rw [mul_one] at hh
    omega
  unfold count HallCount
  omega

theorem monotone (hp : 2 ≤ p)
    (inc : count p m a + p^d ≤ count p (m+d) b + 1) : a ≤ b := by
  by_contra! h
  have h' := abundant_succ (m:=m) hp h
  rcases show d = 0 ∨ d = 1 ∨ d = 2 ∨ 3 ≤ d by omega with rfl|rfl|rfl|h3
  · simp only [Nat.add_zero, pow_zero] at inc
    have := Nat.pow_le_pow_left hp 2
    omega
  · rw [pow_one] at inc
    have := one_le (m:=m) (a:=b) hp
    omega
  · have := two (m:=m) (a:=b) hp
    have := Nat.pow_le_pow_left hp 2
    omega
  · have := strict_growth (m:=m) (a:=b) hp h3
    have := Nat.pow_le_pow_left hp 2
    omega

theorem free_width (hp : 2 ≤ p)
    (inc : count p m a + p^d ≤ count p (m+d) a + 1) : d ≤ 2 := by
  by_contra! hd
  exact (Nat.not_lt.mpr inc) (strict_growth hp hd)

theorem free_double_even (hp : 2 ≤ p)
    (hsplit : count p (m+1) a + p < count p (m+2) a + 1) : m % 2 = 0 := by
  by_contra he
  have hn : (m+1) % 2 = 0 := by omega
  have h := one_even (m:=m+1) (a:=a) hp hn
  change count p (m+2) a + 1 = count p (m+1) a + p at h
  omega

end Hall
end Kourovka1489
