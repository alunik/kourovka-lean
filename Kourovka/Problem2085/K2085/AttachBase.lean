import K2085.Basic

set_option autoImplicit false
noncomputable section
namespace K2085

/-- The features of a finite regular action needed in the attachment argument. -/
structure AttachRegular {α : Type} (w : Word α) (N : ℕ) (Q J : Type) [Fintype J] where
  p : α → Equiv.Perm Q
  tr : Q × Phase w → J
  onto : ∀ a, ∃ s, tr s = a
  orbit : ∀ s t, tr s = tr t ↔ ∃ n : ℕ, (adv w p ^ n) s = t
  odd : Odd (Fintype.card J)
  sep : ∀ (x : α) (u : Q), Function.Injective (fun j : AtGen w x => tr (StateAt w p u j.val))
  many : ∃ (x : α) (i : AtGen w x), ∀ a : J, ∃ f : Fin N ↪ Q,
    (∀ k, tr (StateAt w p (f k) i.val) = a) ∧
    ∀ j : AtGen w x, j ≠ i → Function.Injective (fun k => tr (StateAt w p (f k) j.val))

def HasRegular {α : Type} (w : Word α) : Prop :=
  ∀ N : ℕ, ∃ Q J : Type, ∃ _ : Fintype Q, ∃ _ : Fintype J,
    Nonempty (AttachRegular w N Q J)

end K2085
