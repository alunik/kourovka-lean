import Kourovka1490.Fixed
import Kourovka1490.Late

/-! # Kourovka Notebook 14.90 (Fernández-Alcober) -/

universe u
namespace Kourovka1490

theorem uniform_coincidence : UniformCoincidence.{u} :=
  uniform_of_initial (initial_of_fixed_gap Gap.fixed_gap)

theorem kourovka_14_90 :
    ∀ a : ℕ, ∃ t : ℕ, 1 ≤ t ∧ ∀ p n e : ℕ, p.Prime → e ≤ 1 →
      ∀ (G : Type u) [Group G] [Finite G], Nat.card G = p ^ (2 * n + e) →
        Nat.card (ConjClasses G) = n * (p ^ 2 - 1) + p ^ e + a * (p ^ 2 - 1) * (p - 1) →
          ∀ i : ℕ, t ≤ i → i ≤ Group.nilpotencyClass G + 1 →
            (⊤ : Subgroup G).lowerCentralSeries (i - 1) =
              Subgroup.upperCentralSeries G (Group.nilpotencyClass G + 1 - i) :=
  uniform_coincidence

#print axioms kourovka_14_90

end Kourovka1490
