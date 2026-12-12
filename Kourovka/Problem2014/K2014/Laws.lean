import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic

namespace K2014
variable {A : Type} [Group A]

def cm (x y : A) := x * y * x⁻¹ * y⁻¹
def tr (x y z : A) := cm (cm x y) z

structure Laws (A : Type) [Group A] : Prop where
  ninth (x : A) : x ^ 9 = 1
  met (x y z w : A) : Commute (cm x y) (cm z w)
  cube (x y : A) : cm (x ^ 3) y = (cm x y) ^ 3
  cubeCent (x y z : A) : Commute (cm x y ^ 3) z
  cent (x y z w : A) : Commute (tr x y z) w
  exp (x y z : A) : tr x y z ^ 3 = 1
  mul (x y z w : A) : tr (x * y) z w = tr x z w * tr y z w
  swap (x y z : A) : tr y x z = (tr x y z)⁻¹
  rot (x y z : A) : tr y z x = tr x y z

structure Tests where
  H : Type
  [hg : Group H]
  hl : Laws H
  h1 : H
  h2 : H
  hc : (cm h1 h2) ^ 3 ≠ 1
  D : Type
  [dg : Group D]
  dl : Laws D
  X : D
  Y : D
  Z : D
  xc : X ^ 3 = 1
  yc : Y ^ 3 = 1
  xy : cm X Y = Z ^ 3
  zc : ∀ x : D, Commute Z x
  zn : Z ^ 3 ≠ 1
  dc : ∀ x y : D, (x * y) ^ 3 = x ^ 3 * y ^ 3
  B : Type
  [bg : Group B]
  bl : Laws B
  P : B
  Q : B
  R : B
  bc : ∀ x : B, x ^ 3 = 1
  bn : tr P Q R ≠ 1

attribute [instance] Tests.hg Tests.dg Tests.bg

end K2014
