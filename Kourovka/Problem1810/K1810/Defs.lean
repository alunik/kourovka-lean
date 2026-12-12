import Mathlib

set_option autoImplicit false
open scoped commutatorElement
namespace K1810

variable {G : Type} [Group G]

def Vert (I : Subgroup G) : Prop :=
  I.IsSubnormal ∧ I ≠ ⊥ ∧ ⁅I, I⁆ = I ∧
    ∀ A B : Subgroup G, A.IsSubnormal → B.IsSubnormal → A < I → B < I → A ⊔ B ≠ I

def act (g : G) (I : Subgroup G) : Subgroup G :=
  I.map (MulAut.conj g).toMonoidHom

def orb (X I : Subgroup G) : Set (Subgroup G) :=
  {J | ∃ g ∈ X, act g I = J}

def Moves (X I : Subgroup G) : Prop := ∃ g ∈ X, act g I ≠ I

def Partner (B I J : Subgroup G) : Prop :=
  orb I B = orb J B ∧ ∀ A ∈ orb I B, ∀ i ∈ I, ∀ j ∈ J,
    act i (act j A) = act j (act i A)

def Three {α : Type} (s : Set α) : Prop :=
  ∃ i j k : α, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ s = {i,j,k}

def GoodIn (X : Subgroup G) : Prop :=
  ∀ B I : Subgroup G, Vert B → Vert I → B ≤ X → I ≤ X →
    Moves I B → Moves X I → Three (orb X I) ∧ ∃ J ∈ orb X I, Partner B I J

def Good (G : Type) [Group G] : Prop := GoodIn (⊤ : Subgroup G)
end K1810
