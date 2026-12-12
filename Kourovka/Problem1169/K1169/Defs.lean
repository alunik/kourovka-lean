import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Set.Basic

set_option autoImplicit false
namespace K1169
open Equiv
universe u v
variable {X : Type u} {Y : Type v}

def edge (a b : X) : Set X := {x | x = a ∨ x = b}
def triple (a b c : X) : Prop := a ≠ b ∧ c ∉ edge a b
def carries (f : X ≃ Y) (e : Set X) (p : Set Y) : Prop := ∀ x, f x ∈ p ↔ x ∈ e
def meets (e : Set X) (g : Perm X) : Prop := ∃ x ∈ e, g x ∈ e

def flags (G : Subgroup (Perm X)) : Prop :=
  ∀ a b c x y z : X, triple a b c → triple x y z →
    ∃ g ∈ G, carries g (edge a b) (edge x y) ∧ g c = z

def ordered (G : Subgroup (Perm X)) : Prop :=
  ∀ a b c x y z : X, triple a b c → triple x y z →
    ∃ g ∈ G, g a = x ∧ g b = y ∧ g c = z

def target (G : Subgroup (Perm X)) : Prop := flags G ∧ ¬ ordered G

def ball (D : Subgroup (Perm X)) (r : Perm X) : Set (Perm X) :=
  {g | g ∈ D ∨ ∃ d ∈ D, ∃ t ∈ D, g = d * r * t ∨ g = d * r⁻¹ * t}

def square (L : Set (Perm X)) : Set (Perm X) :=
  {g | ∃ u ∈ L, ∃ v ∈ L, u * v = g}

def test (e : Set X) (L : Set (Perm X)) : Prop :=
  ∀ u ∈ L, ∀ v ∈ L, meets e (u * v) → u * v ∈ L

def rotates (a b c : X) (r : Perm X) : Prop := r a = b ∧ r b = c ∧ r c = a

def admissible (a b c : X) (D : Subgroup (Perm X)) (r : Perm X) : Prop :=
  triple a b c ∧
  (∀ d ∈ D, carries d (edge a b) (edge a b)) ∧
  (∀ z ∉ edge a b, ∃ d ∈ D, d c = z) ∧
  (∀ d ∈ D, d a = b → d b = a → d c = c → False) ∧
  rotates a b c r ∧ test (edge a b) (ball D r)

def stab (G D : Subgroup (Perm X)) (e : Set X) : Prop :=
  ∀ g, g ∈ D ↔ g ∈ G ∧ carries g e e

def realizes (G : Subgroup (Perm X)) (L : Set (Perm X)) : Prop :=
  ∀ g, g ∈ G ↔ g ∈ square L

def transports (f : X ≃ Y) (L : Set (Perm X)) (M : Set (Perm Y)) : Prop :=
  ∀ g : Perm X, g ∈ L ↔ (f.symm.trans (g.trans f)) ∈ M

def construction (X : Type u) : Prop :=
  ∀ (a b c : X) (D : Subgroup (Perm X)) (r : Perm X), admissible a b c D r →
    ∃ G : Subgroup (Perm X), realizes G (ball D r) ∧ target G ∧
      stab G D (edge a b) ∧ (∀ g, g ∈ ball D r ↔ g ∈ G ∧ meets (edge a b) g)

def exhaustion (X : Type u) : Prop :=
  ∀ (G : Subgroup (Perm X)), target G →
    ∀ a b c : X, triple a b c →
      ∃ D : Subgroup (Perm X), stab G D (edge a b) ∧
        (∃ r ∈ G, rotates a b c r) ∧
        ∀ r ∈ G, rotates a b c r → admissible a b c D r ∧ realizes G (ball D r)

def invariant (X : Type u) (Y : Type v) : Prop :=
  ∀ (a b c : X) (D : Subgroup (Perm X)) (r : Perm X)
    (p q s : Y) (E : Subgroup (Perm Y)) (t : Perm Y)
    (G : Subgroup (Perm X)) (H : Subgroup (Perm Y)),
    admissible a b c D r → admissible p q s E t →
    realizes G (ball D r) → realizes H (ball E t) →
    ((∃ f : X ≃ Y, transports f (G : Set (Perm X)) (H : Set (Perm Y))) ↔
     ∃ f : X ≃ Y, carries f (edge a b) (edge p q) ∧ f c = s ∧
       transports f (ball D r) (ball E t))

end K1169
