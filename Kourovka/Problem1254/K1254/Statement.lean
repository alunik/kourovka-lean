import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Order.Hom.Basic

namespace K1254
universe v

/-- The inclusion order of all order-convex lattice subgroups. -/
abbrev CSub (G : Type*) [AddGroup G] [Lattice G] :=
  {S : AddSubgroup G //
    (∀ ⦃a b : G⦄, a ∈ S → b ∈ S → a ⊔ b ∈ S) ∧
    (∀ ⦃a b : G⦄, a ∈ S → b ∈ S → a ⊓ b ∈ S) ∧
    (∀ ⦃a b c : G⦄, a ∈ S → c ∈ S → a ≤ b → b ≤ c → b ∈ S)}

/-- Every convex lattice subgroup maximal subject to missing an element
is normal in the intersection of all strictly larger convex lattice subgroups. -/
def NormalValued (G : Type*) [AddGroup G] [Lattice G] : Prop :=
  ∀ (b : G) (M : CSub G), b ∉ M.1 → (∀ N : CSub G, M < N → b ∈ N.1) →
    ∀ t : G, (∀ N : CSub G, M < N → t ∈ N.1) → ∀ m ∈ M.1, t + m - t ∈ M.1

/-- McCleary's existence question, with no size restriction on the abelian group. -/
def McCleary : Prop :=
  ∃ (G : Type) (_ : AddGroup G) (_ : Lattice G) (_ : AddLeftMono G) (_ : AddRightMono G),
    NormalValued G ∧ ∀ (A : Type v) [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A],
      ¬ Nonempty (CSub G ≃o CSub A)
end K1254
