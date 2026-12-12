import Mathlib.Computability.RE
import Mathlib.GroupTheory.PresentedGroup

/-! Kuznetsov's question 7.25(c), restricted to a uniform four slots per
operation and three slots in the target. A positive sign is encoded by true.
The predicates below do not use the word problem or any special presentation. -/

namespace K725
abbrev Raw (n : ℕ) := List (Fin n × Bool)

def value {n : ℕ} {G : Type} [Group G] (a : Fin n → G) (w : Raw n) : G :=
  FreeGroup.lift a (FreeGroup.mk w)

/-- Finite superpositions starting from the three coordinate projections.
When A is a function group, words operate pointwise. Equality of functions
allows replacement by any identity at every intermediate stage. -/
inductive Built {A : Type} [Group A] (B : List (Raw 4)) (v : Fin 3 → A) : A → Prop
  | var (i) : Built B v (v i)
  | op (b) (hb : b ∈ B) (a : Fin 4 → A) (ha : ∀ i, Built B v (a i)) :
      Built B v (value a b)

/-- Each group may use its own finite superposition, uniform over its inputs. -/
def Expressible (B : List (Raw 4)) (w : Raw 3) : Prop :=
  ∀ (G : Type) [Group G],
    Built (A := (Fin 3 → G) → G) B (fun i a => a i) (fun a => value a w)
end K725
