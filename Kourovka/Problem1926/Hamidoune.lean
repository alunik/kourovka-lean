import Hamidoune.Fixed

/-!
# Kourovka 19.26 (Hamidoune)

For finite subsets of an arbitrary group, bound the deficiency by any
upper bound on 2 and on the sizes of left cosets of subgroups contained
in the twice-represented products. Taking the least such bound gives the
maximum in the Notebook, also when there are no twice-represented products.
-/

set_option autoImplicit false
namespace Hamidoune

theorem kourovka_19_26 {G : Type*} [Group G] [DecidableEq G]
    (A B : Finset G) (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) :
    let AB := Finset.image (fun p => p.1 * p.2) (A ×ˢ B)
    let D := AB.filter (fun z => 2 ≤ ((A ×ˢ B).filter (fun p => p.1 * p.2 = z)).card)
    ∀ m : ℕ, 2 ≤ m →
      (∀ (H : Subgroup G) (g : G), (∀ x ∈ H, g * x ∈ D) → Nat.card H ≤ m) →
      2 * (A.card + B.card) ≤ AB.card + D.card + 2 * m := by
  let T := (supp A B).filter (fun z => 2 ≤ rep A B z)
  change ∀ m : ℕ, 2 ≤ m → Bound T m →
    2 * (A.card + B.card) ≤ (supp A B).card + T.card + 2 * m
  intro m hm2 hm
  have he : outside A B T + T.card = (supp A B).card := outside_double A B
  by_cases h : Mark A B T
  · have hf := fixed_set hA hB h hm2 hm
    unfold score at hf
    omega
  · have hsub : supp A B ⊆ T := by
      intro z hz
      by_contra hne
      have h1 := rep_pos.mpr hz
      have h2 : ¬ 2 ≤ rep A B z := fun he => hne (Finset.mem_filter.mpr ⟨hz,he⟩)
      exact h ⟨z,hne,by omega⟩
    have hk := kemperman (Finset.card_pos.mp (show 0 < A.card by omega))
      (Finset.card_pos.mp (show 0 < B.card by omega)) hsub hm
    omega

#check @kourovka_19_26
#print axioms kourovka_19_26
end Hamidoune
