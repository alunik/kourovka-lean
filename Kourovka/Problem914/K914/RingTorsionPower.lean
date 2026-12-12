import Mathlib.Tactic.Ring

/-! Power estimates for a nilpotent element and its translate by one. -/

set_option autoImplicit false

namespace K914

variable {S : Type*} [CommRing S]

/-- The linear term in an adjoint power, retaining the remainder as a
multiple of the square. -/
private lemma adjoint_expansion (x : S) (m : ℕ) :
    ∃ z : S, (1 + x) ^ m = 1 + (m : S) * x + x ^ 2 * z := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨(m : S) + z * (1 + x), ?_⟩
    rw [pow_succ, hz, Nat.cast_succ]
    ring

/-- If the adjoint power vanishes, multiplying by its exponent raises
the degree in the nilpotent filtration. -/
theorem nsmul_of_adjoint_power {x : S} {N m : ℕ} (hx : x ^ N = 0)
    (hm : (1 + x) ^ m = 1) : (m ^ N) • x = 0 := by
  obtain ⟨z, hz⟩ := adjoint_expansion x m
  have hmul : (m : S) * x = x ^ 2 * (-z) := by
    calc
      _ = 1 + (m : S) * x + x ^ 2 * z - 1 - x ^ 2 * z := by ring
      _ = _ := by rw [← hz, hm]; ring
  have hpow (j : ℕ) : (m : S) ^ j * x = x ^ (j + 1) * (-z) ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ = (m : S) ^ j * ((m : S) * x) := by rw [pow_succ, mul_assoc]
        _ = ((m : S) ^ j * x) * x * (-z) := by rw [hmul]; ring
        _ = _ := by rw [ih]; ring
  rw [nsmul_eq_mul, Nat.cast_pow, hpow, pow_succ, hx, zero_mul, zero_mul]

/-- Conversely, if the additive multiple vanishes, raising to that exponent
raises the degree in the same filtration. -/
theorem adjoint_power_of_nsmul {x : S} {N m : ℕ} (hx : x ^ N = 0)
    (hm : m • x = 0) : (1 + x) ^ (m ^ N) = 1 := by
  rw [nsmul_eq_mul] at hm
  have hpow (j : ℕ) : ∃ y : S, (1 + x) ^ (m ^ j) = 1 + x ^ (j + 1) * y := by
    induction j with
    | zero => exact ⟨1, by simp⟩
    | succ j ih =>
      obtain ⟨y, hy⟩ := ih
      obtain ⟨z, hz⟩ := adjoint_expansion (x ^ (j + 1) * y) m
      have hlin : (m : S) * (x ^ (j + 1) * y) = 0 := by
        rw [pow_succ', ← mul_assoc, ← mul_assoc, hm, zero_mul, zero_mul]
      refine ⟨x ^ j * y ^ 2 * z, ?_⟩
      rw [pow_succ m, pow_mul, hy, hz, hlin]
      ring
  obtain ⟨y, hy⟩ := hpow N
  rw [hy, pow_succ, hx, zero_mul, zero_mul, add_zero]

end K914
