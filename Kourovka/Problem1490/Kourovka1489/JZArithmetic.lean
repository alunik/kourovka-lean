import Kourovka1489.Excess

/-! # Arithmetic for the rank estimate

A slightly weaker threshold than Jaikin-Zapirain's suffices. We count
the elements outside the derived group using just the bound 1-1/p.
This allows a single calculation for odd p and for the two 2-group cases.
-/
namespace Kourovka1489.JZ
open Finset

variable {p d m a t c K z w : ℕ}

theorem layer (hp : 2 ≤ p) (d : ℕ) :
    d * (p^2-1) ≤ 2*(p^d-1) + (p-1)^2 := by
  cases d with
  | zero => simp
  | succ d =>
    induction d with
    | zero =>
      rw [zero_add, pow_one, one_mul]
      have h1 := Nat.sub_add_cancel (show 1 ≤ p by omega)
      have h2 := Nat.sub_add_cancel (show 1 ≤ p^2 by nlinarith)
      nlinarith
    | succ d ih =>
      have hpow : p ≤ p^(d+1) := le_self_pow₀ (by omega) (by omega)
      have h' : 2*p^(d+1) + (p^2-1) ≤ 2*p^(d+1+1) := by
        have hmul := Nat.mul_le_mul_right (p-1) hpow
        have he : p^(d+1)*(p-1)+p^(d+1)=p^(d+1+1) := by
          rw [pow_succ p (d+1), Nat.mul_sub, mul_one, Nat.sub_add_cancel
            (Nat.le_mul_of_pos_right _ (by omega))]
        have hpp : p*(p-1)+p=p^2 := by
          rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (by omega)),
            pow_two]
        have : 2*p ≤ p^2 := by nlinarith
        omega
      rw [Nat.succ_mul]
      omega

theorem inner_lower {G : Type*} [Group G] [Finite G] (hp : p.Prime)
    (hm : Nat.card G = p^m) (hc : 1 ≤ Group.nilpotencyClass G) :
    m * (p^2-1) ≤ width G p 0 * (p^2-1) +
      2*(∑ i ∈ Ico 1 (Group.nilpotencyClass G), (p ^ width G p i - 1)) +
        Group.nilpotencyClass G * (p-1)^2 := by
  let c := Group.nilpotencyClass G
  have h := sum_le_sum (s:=Ico 1 c) (fun i _ => layer hp.two_le (width G p i))
  rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.card_Ico, ← mul_sum, ← sum_mul] at h
  have hu := sum_range_add_sum_Ico (width G p) hc
  rw [sum_range_one, sum_width G hp hm] at hu
  have hx := congrArg (fun n => n * (p^2-1)) hu
  rw [add_mul] at hx
  have hh := Nat.mul_le_mul_right ((p-1)^2) (Nat.sub_le c 1)
  unfold c at *
  omega

theorem hall_upper (hp : 2 ≤ p) (m a : ℕ) :
    2 * Hall.count p m a ≤ m * (p^2-1) + 2*p + 2*a*p^3 := by
  unfold Hall.count HallCount
  have h₁ := Nat.mul_le_mul_right (p^2-1) (show 2*(m/2) ≤ m by omega)
  have h₂ : p^(m%2) ≤ p := by
    simpa using Nat.pow_le_pow_right (show 0 < p by omega) (show m%2 ≤ 1 by omega)
  have h₃ : a * (p^2-1) * (p-1) ≤ a * p^2 * p :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.sub_le _ _)
  linarith

theorem gap (hp : 2 ≤ p) (hc : c ≤ 2*t ∨ (p = 2 ∧ c ≤ 3*t)) :
    t*p + 2*(c*(p-1)^2) ≤ 4*((p-1)*(t*p)) := by
  rcases hc with h | ⟨rfl,h⟩
  · have he := Nat.mul_le_mul_right ((p-1)^2) h
    have hr : p-1+1=p := by omega
    have hh : t*p ≤ 4*t*(p-1) := by
      have := Nat.mul_le_mul_left t (show p ≤ 4*(p-1) by omega)
      linarith
    have hx : 4*((p-1)*(t*p)) = 4*t*(p-1) + 2*(2*t*(p-1)^2) := by
      conv_lhs => rhs; rhs; rhs; rw [← hr]
      ring
    omega
  · norm_num
    omega

theorem threshold (hp : 2 ≤ p) (hc : c ≤ 2*t ∨ (p = 2 ∧ c ≤ 3*t)) (hw : w ≤ 2+a)
    (hinner : m * (p^2-1) ≤ w * (p^2-1) + 2*z + c * (p-1)^2)
    (hK : (p-1)*(t*p) + z ≤ K) (hu : 2*K ≤ m * (p^2-1) + 2*p + 2*a*p^3) :
    t ≤ (6*a+8)*p^2 := by
  have hg := gap hp hc
  have hw' := Nat.mul_le_mul hw (show p^2-1 ≤ p^3 by
    exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have hp' : p ≤ p^3 := le_self_pow₀ (by omega) (by decide)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p by omega)
  have he : (6*a+8)*p^2*p = 2*((2+a)*p^3) + 4*p^3 + 4*(a*p^3) := by ring
  rw [he]
  rw [mul_assoc 2 a] at hu
  omega

end Kourovka1489.JZ
