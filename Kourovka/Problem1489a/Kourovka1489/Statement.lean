import Mathlib

/-!
# Kourovka Notebook 14.89(a)

The exponents are natural numbers, including zero. We use the exact Hall
formula as a hypothesis, so that there is no division or default value in
the definition of abundance. The bound is chosen before the prime and group.
-/
namespace Kourovka1489

universe u

def HallCount (p n e a : ℕ) : ℕ :=
  n * (p ^ 2 - 1) + p ^ e + a * (p ^ 2 - 1) * (p - 1)

/-- The conjecture of O'Brien and Shalev, in the form of a proposition.
The only group hypotheses are finiteness and the specified prime-power order. -/
def UniformCoclass : Prop :=
  ∀ a : ℕ, ∃ r : ℕ, ∀ (p n e : ℕ), p.Prime → e ≤ 1 →
    ∀ (G : Type u) [Group G] [Finite G], Nat.card G = p ^ (2*n + e) →
      Nat.card (ConjClasses G) = HallCount p n e a →
        2*n + e ≤ Group.nilpotencyClass G + r

end Kourovka1489
