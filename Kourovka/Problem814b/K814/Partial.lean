import Mathlib

/-! # Partial embeddings and the levels they realize -/

namespace K814

structure Part (G : Type) [Group G] where
  D : Subgroup G
  fg : D.FG
  f : D →* G
  inj : Function.Injective f

variable {G : Type} [Group G]

def Part.Sub (p q : Part G) : Prop :=
  ∀ x : p.D, ∃ y : q.D, y.val = x.val ∧ q.f y = p.f x

def Part.Hits (r : G → G → Prop) (p : Part G) (t : G) : Prop :=
  ∃ x : p.D, r (p.f x) t ∧ r t (p.f x)

def Part.Good (r : G → G → Prop) (z : G) (p : Part G) : Prop :=
  (∀ x y : p.D, r (p.f x) (p.f y) ↔ r x.val y.val) ∧ ¬ p.Hits r z

end K814
