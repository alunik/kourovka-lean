import Hamidoune.Basic

set_option autoImplicit false
namespace Hamidoune
open Finset
variable {G : Type*} [Group G] [DecidableEq G]

theorem card_le_supp_left {A B : Finset G} (h : B.Nonempty) :
    A.card ≤ (supp A B).card := by
  obtain ⟨b,hb⟩ := h
  rw [← card_rt A b]
  apply card_le_card
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  exact mul_mem ha hb

theorem card_le_supp_right {A B : Finset G} (h : A.Nonempty) :
    B.card ≤ (supp A B).card := by
  obtain ⟨a,ha⟩ := h
  have hj : Function.Injective (fun b : G => a * b) := fun _ _ h => mul_left_cancel h
  rw [← card_image_of_injective B hj]
  apply card_le_card
  intro z hz
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
  exact mul_mem ha hb

private theorem minimize {α : Type*} (P : α → α → Prop) (f : α → α → ℕ)
    (hn : ∃ A B, P A B) :
    ∃ A B, P A B ∧ ∀ X Y, P X Y → f A B ≤ f X Y := by
  classical
  have hex : ∃ n, ∃ A B, P A B ∧ f A B = n := by
    obtain ⟨A,B,h⟩ := hn
    exact ⟨_, A, B, h, rfl⟩
  obtain ⟨A,B,h,e⟩ := Nat.find_spec hex
  refine ⟨A,B,h,fun X Y hXY => ?_⟩
  rw [e]
  exact Nat.find_min' hex ⟨X,Y,hXY,rfl⟩

omit [Group G] [DecidableEq G] in
/-- Maximize the bounded integer objective, breaking ties by minimizing
the second size and then the first. No finiteness of the group is needed. -/
theorem extreme (P : Finset G → Finset G → Prop) (f : Finset G → Finset G → ℤ)
    {u : ℤ} (hb : ∀ A B, P A B → f A B ≤ u) (hn : ∃ A B, P A B) :
    ∃ A B, P A B ∧ ∀ X Y, P X Y → f X Y ≤ f A B ∧
      (f X Y = f A B → B.card ≤ Y.card ∧ (B.card = Y.card → A.card ≤ X.card)) := by
  obtain ⟨U,V,huv,h0⟩ := minimize P (fun X Y => (u - f X Y).toNat) hn
  have hmax : ∀ X Y, P X Y → f X Y ≤ f U V := by
    intro X Y hxy
    have hh := h0 X Y hxy
    have := hb X Y hxy
    omega
  obtain ⟨L,R,⟨hlr,e1⟩,h1⟩ := minimize
    (fun X Y => P X Y ∧ f X Y = f U V) (fun _ Y => Y.card) ⟨U,V,huv,rfl⟩
  obtain ⟨A,B,⟨hab,e2,e3⟩,h2⟩ := minimize
    (fun X Y => P X Y ∧ f X Y = f U V ∧ Y.card = R.card) (fun X _ => X.card)
    ⟨L,R,hlr,e1,rfl⟩
  refine ⟨A,B,hab,fun X Y hxy => ⟨?_,fun he => ⟨?_,fun hc => ?_⟩⟩⟩
  · rw [e2]
    exact hmax X Y hxy
  · rw [e3]
    exact h1 X Y ⟨hxy,he.trans e2⟩
  · exact h2 X Y ⟨hxy,he.trans e2,hc.symm.trans e3⟩

end Hamidoune
