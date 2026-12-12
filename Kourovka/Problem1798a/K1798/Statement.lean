import Mathlib

/-! An identity in n variables is written as a word equal to one.
    An arbitrary equation u = v is represented by u * v⁻¹. -/
namespace K1798
universe u
set_option autoImplicit false

def InVar (G H : Type u) [Group G] [Group H] : Prop :=
  ∀ (n : ℕ) (w : FreeGroup (Fin n)),
    (∀ f : FreeGroup (Fin n) →* G, f w = 1) →
    ∀ f : FreeGroup (Fin n) →* H, f w = 1

/-- A countable list covers all finitely generated members up to isomorphism.
The trivial group permits repetitions, even for the trivial variety. -/
def SmallVar (G : Type u) [Group G] : Prop :=
  ∃ (T : ℕ → Type u) (_ : ∀ i, Group (T i)),
    (∀ i, Group.FG (T i) ∧ InVar G (T i)) ∧
    ∀ (H : Type u) [Group H] [Group.FG H], InVar G H →
      ∃ i, Nonempty (H ≃* T i)

def MaxN (G : Type u) [Group G] : Prop :=
  ∀ N : ℕ → Subgroup G, (∀ i, (N i).Normal) → Monotone N →
    ∃ i, ∀ j, i ≤ j → N j = N i
end K1798
