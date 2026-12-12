import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod

set_option autoImplicit false

namespace Merzlyakov

universe u

abbrev GClass := ∀ (G : Type u) [Group G], Prop

def meet (X Y : GClass.{u}) : GClass.{u} := fun H _ => X H ∧ Y H

variable {G H : Type u} [Group G] [Group H]

def Valid (onto : Bool) (f : G →* H) : Prop :=
  onto = true → Function.Surjective f

def Residual (onto : Bool) (X : GClass.{u}) (A : Type u) [Group A] : Prop :=
  ∀ g : A, g ≠ 1 → ∃ (B : Type u) (_i : Group B), X B ∧
    ∃ f : A →* B, Valid onto f ∧ f g ≠ 1

def Works (onto : Bool) (X Y : GClass.{u}) : Prop :=
  ∀ (A : Type u) [Group A], Residual onto X A → Residual onto Y A →
    Residual onto (meet X Y) A

def Forces (onto : Bool) (X : GClass.{u}) (S : Set G) (w : G) : Prop :=
  ∀ (B : Type u) [Group B], X B → ∀ f : G →* B, Valid onto f →
    (∀ v ∈ S, f v = 1) → f w = 1

def Closed (onto : Bool) (X : GClass.{u}) (S : Set G) : Prop :=
  ∀ w : G, Forces onto X S w → w ∈ S

def Deleted (onto : Bool) (X Y : GClass.{u}) (R : Set G) : Set G :=
  {w | ∀ S : Set G, R ⊆ S → Closed onto X S → Closed onto Y S → w ∈ S}

def WordTest (onto : Bool) (X Y : GClass.{u}) : Prop :=
  ∀ (I : Type u) (a : I) (R : Set (FreeGroup I)),
    Forces onto (meet X Y) R (FreeGroup.of a) →
    FreeGroup.of a ∈ Deleted onto X Y R

def Copies (A : Type u) [Group A] : GClass.{u} :=
  fun B _ => Nonempty (B ≃* A)

def Hereditary (X : GClass.{u}) : Prop :=
  ∀ (A B : Type u) [Group A] [Group B], X B → ∀ f : A →* B, Function.Injective f → X A

def HasTrivial (X : GClass.{u}) : Prop :=
  ∀ (A : Type u) [Group A], Subsingleton A → X A

def Products (X : GClass.{u}) : Prop :=
  ∀ (I : Type u) (A : I → Type u) [∀ i, Group (A i)], (∀ i, X (A i)) → X (∀ i, A i)

def Images (X : GClass.{u}) : Prop :=
  ∀ (A B : Type u) [Group A] [Group B], X A → ∀ f : A →* B, Function.Surjective f → X B

end Merzlyakov
