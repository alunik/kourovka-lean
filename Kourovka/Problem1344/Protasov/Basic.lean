import Mathlib

/-! The four-point demands used in the counterexample to Kourovka 13.44. -/

namespace Protasov

abbrev G := FreeGroup ℕ
abbrev Color := Fin 4
abbrev Request := Color × (Fin 4 → G)
abbrev Star := G × Request

def center (t : Request → ℕ) (s : Star) : G := s.1 * FreeGroup.of (t s.2)

def leaf (s : Star) (j : Fin 4) : G := s.1 * s.2.2 j

def Holds (t : Request → ℕ) (s : Star) (c : G → Color) : Prop :=
  c (center t s) = s.2.1 → ∀ j, c (leaf s j) ≠ s.2.1

def Separable (t : Request → ℕ) : Prop :=
  ∀ S : Finset Star, S.Nonempty → ∃ s ∈ S, ∃ b : G → Bool,
    b (center t s) = true ∧ (∀ j, b (leaf s j) = false) ∧
    ∀ a ∈ S, a ≠ s → ∀ j, b (leaf a j) = b (center t a)

end Protasov
