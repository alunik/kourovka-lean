import Mathlib.Data.Set.Defs
import Mathlib.Algebra.Group.Defs

namespace K1341

def Mark {G : Type} [Group G] (w : G) : Prop :=
  ∃ t : G, t * w = w * t ∧ (¬ ∃ y : G, y ^ 2 = t) ∧ (¬ ∃ y : G, y ^ 2 = w * t)

def Realizes {G : Type} [Group G] (S : ℕ → Set ℤ) (a b : G) (c : ℕ → G) : Prop :=
  (Function.Injective fun m : ℤ => a ^ m) ∧
  (∀ x : G, x * a = a * x → ∃ m : ℤ, x = a ^ m) ∧
  ∀ (i : ℕ) (m : ℤ), Mark (b * a ^ m * c i * (a ^ m)⁻¹) ↔ m ∈ S i

end K1341
