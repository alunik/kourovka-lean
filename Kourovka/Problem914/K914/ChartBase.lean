import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Group.TypeTags.Hom

/-! The chart for one exact product of two core-free abelian factors. -/

set_option autoImplicit false

namespace K914
open scoped commutatorElement

universe u v
variable {G : Type u} [Group G]

/-- The additive group of the ring is identified with the derived subgroup.
The monoid homomorphisms are the two conjugation actions. -/
structure PairChart (A B : Subgroup G) (R : Type v) [NonUnitalCommRing R] where
  emb : Multiplicative R →* G
  emb_inj : Function.Injective emb
  emb_range : emb.range = ⁅A ⊔ B, A ⊔ B⁆
  left : A →* AddMonoid.End R
  right : B →* AddMonoid.End R
  left_inj : Function.Injective left
  right_inj : Function.Injective right
  left_conj (u : A) (x : R) :
    emb (Multiplicative.ofAdd (left u x)) =
      (u : G) * emb (Multiplicative.ofAdd x) * (u : G)⁻¹
  right_conj (v : B) (x : R) :
    emb (Multiplicative.ofAdd (right v x)) =
      (v : G) * emb (Multiplicative.ofAdd x) * (v : G)⁻¹
  commute (u : A) (v : B) : Commute (left u) (right v)
  left_mul (u : A) (x y : R) : left u (x * y) = x * left u y
  right_mul (v : B) (x y : R) : right v (x * y) = x * right v y
  a : R → A
  b : R → B
  lift (x : R) : emb (Multiplicative.ofAdd x) = (a x : G) * (b x : G)⁻¹
  a_adj (x y : R) : a (x + y + x * y) = a x * a y
  b_adj (x y : R) : b (x + y + x * y) = b x * b y
  left_lift (x y : R) : left (a x) y = y + x * y
  right_lift (x y : R) : right (b x) y = y + x * y
  ann (x : R) : (∀ y : R, x * y = 0) → x = 0
  comm : A → B → R
  comm_val (u : A) (v : B) :
    emb (Multiplicative.ofAdd (comm u v)) = ⁅(u : G), (v : G)⁆
  comm_mul (u : A) (v : B) (x : R) :
    comm u v * x = -(((left u - 1) * (right v - 1)) x)
  comm_lift_left (x : R) (v : B) : comm (a x) v = -((right v - 1) x)
  comm_lift_right (u : A) (x : R) : comm u (b x) = -((left u - 1) x)
  swap_left {u u' : A} {v v' : B}
    (h : (v : G) * (u : G) = (u' : G) * (v' : G)) :
    left u' - 1 = (left u - 1) * right v
  swap_right {u u' : A} {v v' : B}
    (h : (v : G) * (u : G) = (u' : G) * (v' : G)) :
    right v' - 1 = (right v - 1) * left u'⁻¹
  swap_lift {u u' : A} {v v' : B}
    (h : (v : G) * (u : G) = (u' : G) * (v' : G)) :
    a (-(left u⁻¹ (comm u v))) = u⁻¹ * u' ∧
      b (-(left u⁻¹ (comm u v))) = v * v'⁻¹

end K914
