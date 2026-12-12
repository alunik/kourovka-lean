import Kourovka1489.JZRank

/-! Arithmetic of passing from a large p-power order on many elements
to a polynomial bound on the order exponent of the group. -/
namespace Kourovka1489.JZ

variable {p m a t d q : ℕ}

theorem square_le_two_pow {n : ℕ} (h : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith

theorem elementary_count_upper (hp : p.Prime) (m a : ℕ) :
    Hall.count p m a ≤ (m+a+1)*p^3 := by
  have hp3 : p ≤ p^3 := le_self_pow₀ hp.one_lt.le (by decide)
  have h1 := hall_upper hp.two_le m a
  have h2 := Nat.mul_le_mul_left m ((Nat.sub_le (p^2) 1).trans
    (Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 3)))
  linarith [Nat.zero_le (m*p^3)]

/-- Here p^d bounds the index and t bounds the dimension of each p-power layer. -/
theorem exponent_bound (hp : p.Prime) (ha : a+1 ≤ t) (hd : d ≤ 4*t)
    (hm : m ≤ d + (q+1)*t) (hc : p^q ≤ Hall.count p m a * p^d) :
    m ≤ 25*t^2 := by
  have hq : q ≤ 20*t := by
    by_contra! hq
    let e := q-(3+d)
    have he : 4 ≤ e := by unfold e; omega
    have hlarge : 12*t ≤ e := by unfold e; omega
    have hsmall : e^2 ≤ m+a+1 := by
      have hx : p^e ≤ m+a+1 := by
        apply Nat.le_of_mul_le_mul_right _ (show 0 < p^(3+d) by exact pow_pos hp.pos _)
        calc
          _ = p^q := by rw [← pow_add, show e + (3+d) = q by unfold e; omega]
          _ ≤ Hall.count p m a * p^d := hc
          _ ≤ (m+a+1)*p^3 * p^d := Nat.mul_le_mul_right _ (elementary_count_upper hp m a)
          _ = _ := by rw [mul_assoc, pow_add]
      exact (square_le_two_pow he).trans ((Nat.pow_le_pow_left hp.two_le e).trans hx)
    have hq' : q + 1 ≤ e + 8*t := by unfold e; omega
    have hq'' := Nat.mul_le_mul_right t hq'
    have hmul := Nat.mul_le_mul_left t hlarge
    have hmul' := Nat.mul_le_mul_left e hlarge
    nlinarith
  have ht := Nat.mul_le_mul_right t (show q+1 ≤ 20*t+1 by omega)
  nlinarith

theorem threshold_pos (hp : p.Prime) (ht : (6*a+8)*p^2 < t) : a+1 ≤ t := by
  have h := Nat.le_mul_of_pos_right (6*a+8) (pow_pos hp.pos 2)
  omega

theorem polynomial_bound (hp : p.Prime) (ht : (6*a+8)*p^2 < t) (ht' : t ≤ (6*a+8)*p^3)
    (hd : d ≤ 4*t) (hm : m ≤ d + (q+1)*t) (hc : p^q ≤ Hall.count p m a * p^d) :
    m ≤ (25*(6*a+8)^2)*p^6 := by
  calc
    _ ≤ 25*t^2 := exponent_bound hp (threshold_pos hp ht) hd hm hc
    _ ≤ 25*((6*a+8)*p^3)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht' 2)
    _ = _ := by ring

end Kourovka1489.JZ
