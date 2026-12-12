import Mathlib.GroupTheory.Nilpotent
import Mathlib.Data.Nat.Log

set_option autoImplicit false

namespace K1845

universe u

def Question : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] (p n : ℕ) [Fact p.Prime],
    Nat.card G = p ^ n →
    Group.nilpotencyClass G = n - 1 →
    let s := Nat.card (Set.range (fun k : ℕ =>
      let A := (⊤ : Subgroup G).lowerCentralSeries (k + 1)
      ⁅A, A⁆))
    Subgroup.derivedSeries G (4 * (Nat.log 2 (s + 2) + 1) + 2) = ⊥

end K1845
