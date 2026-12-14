import K15104.Power

/-! Counterexample to Kourovka 15.104 with n = 2. -/
set_option autoImplicit false
open scoped commutatorElement
namespace K15104
open Aff

/-- The product of two word values generates an infinite cyclic subgroup
of the verbal subgroup, even though every word value squares to one. -/
theorem kourovka_15_104 :
    ∃ (G : Type) (_ : Group G),
      let w : G → G → G := fun x y =>
        let u := ⁅x ^ (4 : ℕ), y⁆
        ⁅u, x * u * x⁻¹⁆
      Group.ResiduallyFinite G ∧
      (∀ x y, w x y ^ (2 : ℕ) = 1) ∧
      (∃ a b c d, orderOf (w a b * w c d) = 0) ∧
      ∃ K : Subgroup G,
        K ≤ Subgroup.closure (Set.range fun p : G × G => w p.1 p.2) ∧
        K.FG ∧ Infinite K := by
  refine ⟨Aff ℤ, inferInstance, residual, law,
    ⟨MulAut.conj r a, MulAut.conj r b, a, b, infinite_order⟩,
    Subgroup.zpowers p, ?_, ?_, infinite_zpowers.mpr (orderOf_eq_zero_iff.mp infinite_order)⟩
  · apply Subgroup.zpowers_le_of_mem
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨(MulAut.conj r a, MulAut.conj r b), rfl⟩)
      (Subgroup.subset_closure ⟨(a,b), rfl⟩)
  · classical
    apply Subgroup.isMulFG_iff.mpr
    exact ⟨{p}, by rw [Finset.coe_singleton, ← Subgroup.zpowers_eq_closure]⟩

end K15104
