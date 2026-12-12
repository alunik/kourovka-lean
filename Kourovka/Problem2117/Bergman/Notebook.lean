import Bergman.Section

/-! A counterexample to Kourovka 21.17 (G. M. Bergman, Question 27).
The index set on the right is unrestricted. All groups in the finite
power on the left are the same explicit metabelian group. -/
set_option autoImplicit false

namespace Bergman
universe u

/-- The fixed section does not embed in any quotient on the right. -/
theorem no_embedding {I : Type*} (S : I → Subgroup G) {Q : Type*} [Group Q]
    (π : (∀ i, S i) →* Q) (hπ : Function.Surjective π)
    (f : T →* Q) (hf : Function.Injective f) : False :=
  Witness.failure ((law_of_product S π hπ).pull f hf)

/-- The singleton class consisting of G disproves the proposed inclusion. -/
theorem kourovka_21_17 :
    ∃ (G : Type) (_ : Group G) (T : Type) (_ : Group T),
      IsMulCommutative (_root_.commutator G) ∧
      (∃ (ι : Type) (_ : Fintype ι) (B : Subgroup (ι → G)) (q : B →* T),
        Function.Surjective q) ∧
      ∀ (I : Type u) (S : I → Subgroup G) (Q : Type u) [Group Q]
        (π : (∀ i, S i) →* Q), Function.Surjective π →
        ∀ f : T →* Q, ¬ Function.Injective f
    := by
  refine ⟨G, inferInstance, T, inferInstance, G.metabelian,
    ⟨F, inferInstance, B, q, QuotientGroup.mk'_surjective N⟩, ?_⟩
  intro I S Q inst π onto f
  exact no_embedding S π onto f

end Bergman
