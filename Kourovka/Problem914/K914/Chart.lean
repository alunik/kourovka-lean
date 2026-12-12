import K914.ChartSwap
import K914.ChartLifts
import K914.Pair

/-! # The commutative radical-ring chart of a core-free pair -/

set_option autoImplicit false
namespace K914
universe u

open ChartAux
open scoped ChartAux

/-- The additive ring in the construction is the derived subgroup with
addition given by its old group law. Its adjoint group is represented
simultaneously by its two matched families of lifts. -/
theorem pair_chart {G : Type u} [Group G] {A B : Subgroup G}
    (hA : ∀ a ∈ A, ∀ a' ∈ A, Commute a a')
    (hB : ∀ b ∈ B, ∀ b' ∈ B, Commute b b')
    (hAB : ∀ g ∈ A ⊔ B, ∃ a ∈ A, ∃ b ∈ B, g = a * b)
    (hcA : ∀ a ∈ A, (∀ b ∈ B, b * a * b⁻¹ ∈ A) → a = 1)
    (hcB : ∀ b ∈ B, (∀ a ∈ A, a * b * a⁻¹ ∈ B) → b = 1) :
    ∃ (R : Type u) (_ : NonUnitalCommRing R), Nonempty (PairChart A B R) := by
  let cfg : Setup A B :=
    { abA := hA
      abB := hB
      split := hAB
      disj := pair_disjoint hB hcA
      abD := pair_derived_comm hA hB hAB
      fixA := pair_derived_centralizer_left hA hB hAB hcA hcB
      fixB := pair_derived_centralizer_right hA hB hAB hcA hcB }
  let Rinst : NonUnitalCommRing (Row A B) := ChartAux.ring A B
  refine ⟨Row A B, Rinst, ⟨?_⟩⟩
  exact
    { emb := emb
      emb_inj := fun _ _ he => Multiplicative.toAdd.injective (inj he)
      emb_range := emb_range
      left := left A B
      right := right A B
      left_inj := left_inj hcA
      right_inj := right_inj hcB
      left_conj := left_val
      right_conj := right_val
      commute := commute
      left_mul := left_prod
      right_mul := right_prod
      a := a
      b := b
      lift := lift
      a_adj := fun x y => (adj_lifts x y).1
      b_adj := fun x y => (adj_lifts x y).2
      left_lift := left_lift
      right_lift := right_lift
      ann := ann
      comm := comm
      comm_val := val_comm
      comm_mul := comm_prod
      comm_lift_left := comm_lift_left
      comm_lift_right := comm_lift_right
      swap_left := swap_left
      swap_right := swap_right
      swap_lift := swap_lift }

end K914

