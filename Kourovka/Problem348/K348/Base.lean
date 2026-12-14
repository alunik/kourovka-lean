import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Finiteness

set_option autoImplicit false
universe u
namespace K348

abbrev Cls := ∀ (G : Type u), [Group G] → Prop

def Generates (C : Cls.{u}) (G : Type u) [Group G] : Prop :=
  ∀ M : Subgroup G, (∀ N : Subgroup G, N.Normal → C N → N ≤ M) → M = ⊤

structure Radical (C : Cls.{u}) : Prop where
  image : ∀ {G H : Type u} [Group G] [Group H] (f : G →* H), Function.Surjective f → C G → C H
  normal : ∀ {G : Type u} [Group G] (N : Subgroup G), N.Normal → C G → C N
  join : ∀ {G : Type u} [Group G], Generates C G → C G

def ProdCls (C B : Cls.{u}) : Cls.{u} := fun G _ =>
  ∃ (N : Subgroup G) (_ : N.Normal), C N ∧ B (G ⧸ N)

def Nonunit (C : Cls.{u}) : Prop := ∃ (G : Type u) (_ : Group G), Nontrivial G ∧ C G

def Indecomposable (C : Cls.{u}) : Prop :=
  Radical C ∧ Nonunit C ∧ ∀ X Y : Cls.{u}, Radical X → Radical Y →
    Nonunit X → Nonunit Y → ProdCls X Y ≠ C

structure Table where
  carrier : Type u
  [str : Group carrier]

attribute [instance] Table.str

instance : CoeSort Table.{u} (Type u) := ⟨Table.carrier⟩

def Onto (A B : Type u) [Group A] [Group B] : Prop :=
  ∃ f : A →* B, Function.Surjective f

structure Vertex where
  A : Table.{u}
  B : Table.{u}

def Fits (v : Vertex.{u}) (G : Type u) : Prop :=
  Nonempty (G ↪ v.A) ∨ Nonempty (G ↪ v.B)

def Above (w v : Vertex.{u}) : Prop :=
  Onto w.A v.A ∧ Onto w.B v.B

inductive Mark (R : Cls.{u}) (v : Vertex.{u}) (S : Table.{u}) :
    ∀ {G : Type u} [Group G], G → Prop
  | seed (x : S) : Mark R v S x
  | one {G : Type u} [Group G] : R G → Fits v G → Mark R v S (1 : G)
  | div {G : Type u} [Group G] {x y : G} :
      Mark R v S x → Mark R v S y → Mark R v S (x / y)
  | image {G H : Type u} [Group G] [Group H] (f : G →* H) :
      Function.Surjective f → {x : G} → Mark R v S x → Mark R v S (f x)
  | up {G : Type u} [Group G] {N : Subgroup G} :
      N.Normal → R G → Fits v G → {x : N} → Mark R v S x → Mark R v S (x : G)
  | down {G : Type u} [Group G] {N : Subgroup G} :
      N.Normal → {x : N} → Mark R v S (x : G) → Mark R v S x

def Full (R : Cls.{u}) (v : Vertex.{u}) (S : Table.{u}) (G : Type u) [Group G] : Prop :=
  R G ∧ ∀ x : G, Mark R v S x

def Safe (R : Cls.{u}) (v : Vertex.{u}) : Prop :=
  Nontrivial v.A ∧ Nontrivial v.B ∧ R v.A ∧ R v.B ∧
  ∀ (E : Type u) [Group E], Fits v E → ∀ (L : Subgroup E) (_ : L.Normal),
    Full R v v.A L → Full R v v.B (E ⧸ L) → R E

def Labels (v : Vertex.{u}) (G : Type u) [Group G] : Prop :=
  ∃ (N : Subgroup G) (_ : N.Normal), Onto v.A N ∧ Onto v.B (G ⧸ N)

structure Cover (R : Cls.{u}) (C : Set Vertex.{u}) : Prop where
  safe : ∀ v ∈ C, Safe R v
  chain : ∀ v ∈ C, ∀ w ∈ C, Above w v ∨ Above v w
  labels : ∀ (G : Type u) [Group G], R G → ∃ v ∈ C, Labels v G

def Bounded (C : Set Vertex.{u}) : Prop :=
  ∀ (ι : Type u) (s : ι → Vertex.{u}), (∀ i, s i ∈ C) → ∀ D : Type u,
    ∃ w ∈ C, Fits w D ∧ ∀ i, Above w (s i)

def LocFinP (p : ℕ) : Cls.{u} := fun G _ =>
  IsPGroup p G ∧ ∀ H : Subgroup G, H.FG → Finite H

end K348
