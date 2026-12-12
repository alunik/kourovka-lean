import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Group

/-! The words used in the reduction. Permutations multiply right to left. -/
namespace K725
variable {A : Type*} [Group A]

def bracket (a b : A) := a * b * a⁻¹ * b⁻¹

def moved (x y z : A) (s : ℕ) := (((x * y)^4)^s)⁻¹ * z * ((x * y)^4)^s

def code (x y z : A) (i : ℕ) :=
  bracket (moved x y z (6 + 2*i) * moved x y z 2)
    (bracket (bracket (moved x y z 1) (moved x y z 2)) (moved x y z 4))

end K725
