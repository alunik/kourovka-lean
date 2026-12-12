import K2148.Quasi
import Mathlib.Tactic.Group

/-!
# A commutator factorization of the three boundary powers

For Wₘ = (xy)ᵐ y⁻ᵐ x⁻ᵐ, the quotient Wₘ₊₂ Wₘ⁻¹ is the conjugate by
(xy)ᵐ of the commutator of (xy)x and y⁻ᵐ(xy)⁻¹. Thus every increase
of two in the degree costs at most one additional commutator.
-/

namespace K2148

variable {G : Type} [Group G]

/-- Here a, b and c will stand for the m-th powers of xy, y and x.
Splitting the new y-power as y b y makes this a free group identity. -/
private theorem pants_step (x y a b c : G) :
    ∃ p q : G, p * q * p⁻¹ * q⁻¹ * (a * b⁻¹ * c⁻¹) =
      (a * (x * y) ^ 2) * (y * b * y)⁻¹ * (c * x ^ 2)⁻¹ := by
  refine ⟨a * (x * y * x) * a⁻¹, a * (b⁻¹ * (x * y)⁻¹) * a⁻¹, ?_⟩
  simp only [pow_two]
  group

/-- For odd degree 2n+1 there is a factorization with exactly n handles. -/
theorem pants_exact (x y : G) (n : ℕ) :
    ∃ L : List (G × G), handles L =
      (x * y) ^ (2*n+1) * (y ^ (2*n+1))⁻¹ * (x ^ (2*n+1))⁻¹ ∧ L.length = n := by
  induction n with
  | zero => exact ⟨[], by simp [handles, mul_assoc], rfl⟩
  | succ n ih =>
    obtain ⟨L, hL, hl⟩ := ih
    let m := 2*n+1
    obtain ⟨p, q, h⟩ := pants_step x y ((x * y) ^ m) (y ^ m) (x ^ m)
    refine ⟨(p,q) :: L, ?_, by rw [List.length_cons, hl]⟩
    change p * q * p⁻¹ * q⁻¹ * handles L = _
    have hy : y ^ (m+2) = y * y ^ m * y := by rw [pow_succ, pow_succ']
    rw [hL, show 2*n.succ+1 = m+2 by unfold m; omega,
      pow_add (x*y) m 2, hy, pow_add x m 2]
    exact h

theorem pants (x y : G) (n : ℕ) :
    ∃ L : List (G × G), handles L =
      (x * y) ^ (2*n+1) * (y ^ (2*n+1))⁻¹ * (x ^ (2*n+1))⁻¹ ∧ L.length ≤ n+3 := by
  obtain ⟨L, h, hl⟩ := pants_exact x y n
  exact ⟨L, h, hl.le.trans (Nat.le_add_right _ _)⟩

end K2148
