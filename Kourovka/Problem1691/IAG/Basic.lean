import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.SetTheory.Cardinal.Arithmetic

set_option autoImplicit false
noncomputable section
namespace IAG
open FreeGroup Cardinal
universe u
abbrev Aut (X : Type u) := MulAut (FreeGroup X)
variable {X : Type u}
def IA (a : Aut X) : Prop := ∀ w, Abelianization.of (a w) = Abelianization.of w
def span (S : Set X) : Subgroup (FreeGroup X) := Subgroup.closure (of '' S)
def Cl (a : Aut X) (S : Set X) : Prop :=
  ∀ x ∈ S, a (of x) ∈ span S ∧ a⁻¹ (of x) ∈ span S
def Supp (a : Aut X) (S : Set X) : Prop := Cl a S ∧ ∀ x ∉ S, a (of x) = of x
def Ag (a b : Aut X) (S : Set X) : Prop := ∀ x ∈ S, a (of x) = b (of x)
def Small (S : Set X) : Prop := #S < #X
def LF (a : Aut X) (S : Set X) : Prop :=
  ∀ x ∈ S, ∃ T : Set X, T.Finite ∧ x ∈ T ∧ T ⊆ S ∧ Cl a T
def ren (p : Equiv.Perm X) : Aut X := freeGroupCongr p
structure Pattern (X : Type u) where
  P : Set X
  L : Set X
  fp : P.Finite
  fl : L.Finite
  dis : Disjoint P L
  a : Aut X
  ia : IA a
  su : Supp a (P ∪ L)
  fixP : ∀ x ∈ P, a (of x) = of x
def Real (a : Aut X) (p : Pattern X) (r : Equiv.Perm X) : Prop :=
  (∀ x ∈ p.P, r x = x) ∧ ∀ x ∈ p.L, a (of (r x)) = ren r (p.a (of x))
def Rich (a : Aut X) : Prop :=
  IA a ∧ LF a Set.univ ∧ ∀ (p : Pattern X) (E : Set X), Small E →
    ∃ r : Equiv.Perm X, Disjoint (r '' p.L) E ∧ Real a p r
end IAG
