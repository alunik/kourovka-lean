import K2085.VoltageColor

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace K2085.Voltage

def Synchronization : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (L : I → E → ℤ),
    (∀ a : I, ∃ e, L a e ≠ 0) →
    (∀ a b : I, a ≠ b → ∃ e, L a e ≠ 0 ∧ L b e = 0) →
    ∀ N : ℕ, ∃ (P B : ℕ) (_ : NeZero P) (z : E → ZMod P),
      0 < B ∧ N * B ≤ P ∧
      (∀ a : I, ∀ y : ZMod P, ∃ k : ℕ, k < P ∧ y = k • (∑ e, L a e • z e)) ∧
      ∀ i : Fin N, ∀ δ : I → ZMod P, ∃ t : ZMod P, ∀ a : I, ∃ k : ℕ,
        i.val * B ≤ k ∧ k < (i.val + 1) * B ∧ t = δ a + k • (∑ e, L a e • z e)

theorem join_with_sync (hs : Synchronization)
    {α V I : Type} [Fintype α] [Fintype V] [Fintype I] (w : Word α) (R : Rich w V I) :
    ∃ U : Type, ∃ _ : Fintype U, ∃ Y : Window w U, Joined w U Y := by
  obtain ⟨x,i,hr⟩ := R.room
  have hroom : Room R x i := hr
  obtain ⟨l,hl⟩ := exists_schedule hroom
  have h₁ (a : I) : ∃ e, form R a e ≠ 0 := by
    obtain ⟨e,he,_⟩ := exclusive_edge hroom a ∅ (by simp) (by simp)
    exact ⟨e,he⟩
  have h₂ (a b : I) (hab : a ≠ b) : ∃ e, form R a e ≠ 0 ∧ form R b e = 0 := by
    obtain ⟨e,he,he'⟩ := exclusive_edge hroom a {b} (by simp [hab]) (by simp)
    exact ⟨e,he,he' b (by simp)⟩
  obtain ⟨P,B,hP,z,_,hb,hc,ht⟩ := hs (form R) h₁ h₂ l.length
  have hcov : Covers R z := by
    intro a y
    rw [shift_form]
    exact hc a y
  have hsync : Syncs R z l.length B := by
    unfold Syncs
    simp_rw [shift_form]
    exact ht
  obtain ⟨A⟩ := slots_exists l hcov hb hsync
  let _ := hP
  exact ⟨V × ZMod P,inferInstance,A.window i,A.joined i hl⟩

end K2085.Voltage
