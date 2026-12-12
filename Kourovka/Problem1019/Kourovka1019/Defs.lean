import Mathlib

/-! Levchuk's problem 10.19. Both families live on the same ring. -/

set_option autoImplicit false
universe u
namespace Levchuk

variable {R : Type u} [NonUnitalRing R]

def circ (a b : R) : R := a + b + a * b
def bracket (a b : R) : R := a * b - b * a

/-- Every element has a two-sided quasi-inverse. -/
def Radical (R : Type u) [NonUnitalRing R] : Prop :=
  ∀ a : R, ∃ b : R, circ a b = 0 ∧ circ b a = 0

def CircleNormal (S : Set R) : Prop :=
  0 ∈ S ∧
  (∀ a ∈ S, ∀ b ∈ S, circ a b ∈ S) ∧
  (∀ a ∈ S, ∀ b, circ a b = 0 → b ∈ S) ∧
  (∀ a ∈ S, ∀ r s, circ r s = 0 → circ (circ r a) s ∈ S)

def LieSet (S : Set R) : Prop :=
  0 ∈ S ∧ (∀ a ∈ S, -a ∈ S) ∧ (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) ∧
  (∀ a ∈ S, ∀ r : R, bracket a r ∈ S)

def Agreement (R : Type u) [NonUnitalRing R] : Prop :=
  ∀ S : Set R, CircleNormal S ↔ LieSet S

/-- The empty list contributes x itself. -/
def D (x : R) : AddSubgroup R :=
  AddSubgroup.closure (Set.range fun rs : List R => rs.foldl bracket x)

def Edge (x s t : R) : Prop :=
  ∃ a b : R, s = circ a b ∧ t = circ (circ a x) b

/-- Reflexive symmetric transitive closure gives undirected finite paths. -/
def C (x : R) : Set R := {t | Relation.EqvGen (Edge x) 0 t}

def Principal (R : Type u) [NonUnitalRing R] : Prop :=
  ∀ x : R, C x = (D x : Set R)

def Mixed (R : Type u) [NonUnitalRing R] : Prop :=
  ∀ x y : R, ∃ u ∈ D x, ∃ v ∈ D y, x * y = u + v

def LiftTest (R : Type u) [NonUnitalRing R] : Prop :=
  ∀ x y : R, ∃ u ∈ D x, ∃ v ∈ D y, x + y = u + (x + y) * u + v

end Levchuk
