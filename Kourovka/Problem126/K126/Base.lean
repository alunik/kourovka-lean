import Mathlib

/-! Data for the construction answering Kourovka 12.6. -/

set_option autoImplicit false
noncomputable section
namespace K126

abbrev F := FreeGroup Bool
abbrev k := ZMod 7
abbrev V := k → k
abbrev a : F := FreeGroup.of false
abbrev b : F := FreeGroup.of true

def Full (v : V) : Prop := ∀ j, v j ≠ 0

/-- A monomial action and the facts about it needed below. -/
structure Action where
  ρ : F →* (V ≃ₗ[k] V)
  σ : F →* Multiplicative k
  fixed : ∀ w : F, ∃ v : V, ρ w v = v ∧ (σ w ≠ 1 → Full v)
  moving : ∀ w : F, σ w ≠ 1 → ρ (w ^ 7) = 1
  preserves : ∀ (w : F) (v : V), Full v → Full (ρ w v)
  diagonal : ∀ (w : F) (v : V), σ w = 1 → v 0 = 0 → ρ w v 0 = 0
  shift : σ a ≠ 1
  at_a : ∀ (v : V) (j : k), ρ a v j = v (j - 1)
  at_b : ∀ (v : V) (j : k), ρ b v j = (if j = 0 then 2 else if j = 1 then 4 else 1) * v j

end K126
