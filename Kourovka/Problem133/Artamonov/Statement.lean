import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Basic.ExistsUnique
import Mathlib.Data.Set.Countable


set_option autoImplicit false

namespace Artamonov

def M (G : Type*) [Group G] : Prop :=
  (∀ x : G, x ^ 6 = 1) ∧
  (∀ x y z t : G, Commute (x * y * x⁻¹ * y⁻¹) (z * t * z⁻¹ * t⁻¹))

def CountablyGenerated (G : Type*) [Group G] : Prop :=
  ∃ s : Set G, s.Countable ∧ Subgroup.closure s = ⊤

/-- Lifting along every surjective homomorphism between members of the variety. -/
def Projective.{u, v} (P : Type) [Group P] : Prop :=
  ∀ (A : Type u) (B : Type v) [Group A] [Group B], M A → M B →
    ∀ q : A →* B, Function.Surjective q → ∀ f : P →* B,
      ∃ g : P →* A, q.comp g = f

/-- The factors may be arbitrary countably generated members of the variety.
    The universal property is tested against every small member. -/
def CoproductOfCountable.{w, z} (P : Type) [Group P] : Prop :=
  ∃ (J : Type z) (H : J → Type w) (inst : ∀ j, Group (H j)),
    letI : ∀ j, Group (H j) := inst
    (∀ j, M (H j) ∧ CountablyGenerated (H j)) ∧
    ∃ i : ∀ j, H j →* P,
      ∀ (X : Type) [Group X], M X → ∀ f : ∀ j, H j →* X,
        ∃! g : P →* X, ∀ j, g.comp (i j) = f j

end Artamonov
