import Mathlib.Data.Set.Countable
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Monotone.Basic

namespace ProdMin

abbrev Colour := Option (ℕ × ℕ × ℕ)

structure Alphabet where
  I : Type
  ord : LinearOrder I
  ne : Nonempty I
  max : NoMaxOrder I
  bound : ∀ s : Set I, s.Countable → ∃ x, ∀ y ∈ s, y < x
  c : I → I → Colour
  symm : ∀ a b, c a b = c b a
  diag : ∀ a, c a a = none
  fresh : ∀ (s : Finset I) (x : I), ∃ y, x < y ∧ ∀ z ∈ s, c z y = none
  pattern : ∀ (m : ℕ) (S : Set (Fin m → I)),
    (∀ x : I, ∃ f ∈ S, StrictMono f ∧ ∀ i, x < f i) →
    ∀ C : Fin m → Fin m → Colour, ∃ f ∈ S, ∃ g ∈ S, StrictMono f ∧ StrictMono g ∧
    (∀ i j, f i < g j) ∧ ∀ i j, c (f i) (g j) = C i j

attribute [instance] Alphabet.ord Alphabet.ne Alphabet.max

end ProdMin
