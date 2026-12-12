import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.Order.Group.End

/-! The existence clause of Lodha and Navas, Kourovka Notebook 21.80. -/
namespace K2180

def Question : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : LinearOrder G),
    Nontrivial G ∧ Group.FG G ∧ (∀ a b c : G, b ≤ c → a * b ≤ a * c) ∧
    ∀ x y : G, x ≠ 1 → y ≠ 1 → ∃ t : G, t * x * t⁻¹ = y

end K2180
