import K1411.Count
import K1411.Pair
import K1411.Values

/-! A minimal supplement to E₂ in SL₂(ℚ[X][Y]), Kourovka Notebook 14.11.
The set itself generates the kernel of specialization Y = 0. -/

namespace K1411

theorem kourovka_14_11 :
    ∃ A : Set G, Subgroup.closure A = spec.ker ∧
      elementary R ⊔ Subgroup.closure A = ⊤ ∧
      (∀ a ∈ A, elementary R ⊔ Subgroup.closure (A \ {a}) ≠ ⊤) ∧
      (∀ T : Set G, elementary R ⊔ Subgroup.closure T = ⊤ → T.Infinite) := by
  let _ : Countable G := countable_G
  exact paired (elementary R) spec.ker spec_sup score score_mul elementary_zero basis_lift

end K1411
