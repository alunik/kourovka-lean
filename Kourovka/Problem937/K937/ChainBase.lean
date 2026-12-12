import Mathlib

namespace K937

/-- Finite quotients separating points, with each successive kernel trivial
or of order two. Repetition allows the same indexing for every product. -/
structure Chain (P : Type) [Group P] [TopologicalSpace P] where
  H : ℕ → Type
  [grp : ∀ n, Group (H n)]
  [fin : ∀ n, Finite (H n)]
  [zero : Subsingleton (H 0)]
  proj : ∀ n, P →* H n
  onto : ∀ n, Function.Surjective (proj n)
  op : ∀ n, IsOpen ((proj n).ker : Set P)
  step : ∀ n, H (n+1) →* H n
  compat : ∀ n x, step n (proj (n+1) x) = proj n x
  small : ∀ n, Nat.card (step n).ker = 1 ∨ Nat.card (step n).ker = 2
  sep : ∀ x : P, (∀ n, proj n x = 1) → x = 1

attribute [instance] Chain.grp Chain.fin Chain.zero

theorem Chain.step_onto {P : Type} [Group P] [TopologicalSpace P]
    (c : Chain P) (n : ℕ) : Function.Surjective (c.step n) := by
  intro y
  obtain ⟨x, rfl⟩ := c.onto n y
  exact ⟨_, c.compat n x⟩

end K937
