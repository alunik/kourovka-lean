import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.ResiduallyFinite

/-! Local properties and the two alternatives in problem 4.19. -/
namespace K419

def LF (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → Finite H

def LS (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → Group.IsSolvable H

def MLS {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  LS H ∧ ∀ K : Subgroup G, H ≤ K → LS K → K ≤ H

def IsoCondition (G : Type*) [Group G] : Prop :=
  ∀ U V : Subgroup G, MLS U → MLS V → Nonempty (U ≃* V)

def ConjCondition (G : Type*) [Group G] : Prop :=
  ∀ U V : Subgroup G, MLS U → MLS V → ∃ g : G, U.map (MulAut.conj g).toMonoidHom = V

end K419
