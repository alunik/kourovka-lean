import Mathlib

namespace K345
open scoped commutatorElement
open Subgroup

/-- A subnormal chain of length d, allowing repeated terms. -/
inductive Chain {G : Type*} [Group G] : ℕ → Subgroup G → Subgroup G → Prop
  | zero (A : Subgroup G) : Chain 0 A A
  | step {d : ℕ} {A B C : Subgroup G} (prev : Chain d B C)
      (sub : A ≤ B) (norm : ∀ x ∈ B, ∀ y ∈ A, x * y * x⁻¹ ∈ A) : Chain (d+1) A C

end K345
