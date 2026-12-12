import Mathlib.Algebra.Group.Basic

namespace K2148

variable {G : Type} [Group G]

/-- No positive power of this element is conjugate to its inverse. -/
def Orientation (a : G) : Prop :=
  ∀ (g : G) (n : ℕ), 0 < n → g * a^n * g⁻¹ ≠ (a^n)⁻¹

end K2148
