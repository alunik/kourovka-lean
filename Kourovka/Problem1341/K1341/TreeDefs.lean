import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.Group.Defs

/-!
# Ordered abelian group trees

We use the metric characterization of a Λ-tree. In addition to the metric
axioms, every requested distance along a segment is realized, every triangle
has a median, and the four-point inequality holds. The median condition is
important when Λ is not 2-divisible.
-/

namespace K1341

/-- A Λ-tree in the geodesic, median, four-point formulation. -/
structure TreeMetric {X Λ : Type} [AddCommGroup Λ] [LinearOrder Λ]
    [IsOrderedAddMonoid Λ] (d : X → X → Λ) : Prop where
  nonneg (x y : X) : 0 ≤ d x y
  eq_zero (x y : X) : d x y = 0 ↔ x = y
  symm (x y : X) : d x y = d y x
  triangle (x y z : X) : d x z ≤ d x y + d y z
  geodesic (x y : X) (t : Λ) : 0 ≤ t → t ≤ d x y →
    ∃ p, d x p = t ∧ d x p + d p y = d x y
  median (x y z : X) : ∃ p, d x p + d p y = d x y ∧
    d y p + d p z = d y z ∧ d z p + d p x = d z x
  four_point (x y z w : X) :
    d x y + d z w ≤ max (d x z + d y w) (d x w + d y z)

/-- A group admits a free isometric action without inversions on a nonempty
Λ-tree for some linearly ordered abelian group Λ. -/
def TreeFree (G : Type) [Group G] : Prop :=
  ∃ (Λ : Type) (_ : AddCommGroup Λ) (_ : LinearOrder Λ) (_ : IsOrderedAddMonoid Λ)
    (X : Type) (_ : Nonempty X) (d : X → X → Λ) (_ : MulAction G X),
    TreeMetric d ∧
    (∀ (g : G) (x y : X), d (g • x) (g • y) = d x y) ∧
    (∀ (g : G) (x : X), g • x = x → g = 1) ∧
    (∀ (g : G) (x y : X), g • x = y → g • y = x → x = y)

end K1341
