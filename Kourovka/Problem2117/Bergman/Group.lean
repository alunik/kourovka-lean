import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The order-625 group and its commutator calculus. -/
set_option autoImplicit false
namespace Bergman
open scoped commutatorElement
abbrev F := ZMod 5
instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

@[ext] structure G where
  a : F
  b : F
  c : F
  d : F

namespace G

instance : Mul G where
  mul x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b,
    x.d + y.d + 2*x.a*y.c + x.a^2*y.b⟩
instance : One G := ⟨⟨0,0,0,0⟩⟩
instance : Inv G where
  inv x := ⟨-x.a, -x.b, -x.c + x.a*x.b, -x.d + 2*x.a*x.c - x.a^2*x.b⟩

@[simp] theorem mul_a (x y : G) : (x*y).a = x.a + y.a := rfl
@[simp] theorem mul_b (x y : G) : (x*y).b = x.b + y.b := rfl
@[simp] theorem mul_c (x y : G) : (x*y).c = x.c + y.c + x.a*y.b := rfl
@[simp] theorem mul_d (x y : G) : (x*y).d = x.d + y.d + 2*x.a*y.c + x.a^2*y.b := rfl
@[simp] theorem inv_a (x : G) : (x⁻¹).a = -x.a := rfl
@[simp] theorem inv_b (x : G) : (x⁻¹).b = -x.b := rfl
@[simp] theorem inv_c (x : G) : (x⁻¹).c = -x.c + x.a*x.b := rfl
@[simp] theorem inv_d (x : G) : (x⁻¹).d = -x.d + 2*x.a*x.c - x.a^2*x.b := rfl
@[simp] theorem one_a : (1:G).a = 0 := rfl
@[simp] theorem one_b : (1:G).b = 0 := rfl
@[simp] theorem one_c : (1:G).c = 0 := rfl
@[simp] theorem one_d : (1:G).d = 0 := rfl

instance group : Group G where
  mul_assoc x y z := by ext <;> simp only [mul_a,mul_b,mul_c,mul_d] <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  inv_mul_cancel x := by ext <;> simp; ring

def det (x y : G) := x.a*y.b - x.b*y.a

@[simp] theorem br_a (x y : G) : (⁅x,y⁆).a = 0 := by
  simp [commutatorElement_def]
@[simp] theorem br_b (x y : G) : (⁅x,y⁆).b = 0 := by
  simp [commutatorElement_def]
@[simp] theorem br_c (x y : G) : (⁅x,y⁆).c = det x y := by
  simp [commutatorElement_def, det]
  ring
theorem br_d (x y : G) : (⁅x,y⁆).d =
    2*x.a*y.c - 2*y.a*x.c + x.a^2*y.b - y.a^2*x.b := by
  simp [commutatorElement_def]
  ring

def tailGroup : Subgroup G where
  carrier := {x | x.a = 0 ∧ x.b = 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨by simp [hx, hy], by simp [hx', hy']⟩
  inv_mem' := by
    rintro x ⟨hx, hx'⟩
    exact ⟨by simp [hx], by simp [hx']⟩

theorem metabelian : IsMulCommutative (_root_.commutator G) := by
  have sub : _root_.commutator G ≤ tailGroup :=
    Subgroup.commutator_le.mpr fun x _ y _ => ⟨br_a x y, br_b x y⟩
  rw [isMulCommutative_iff]
  rintro ⟨x,hx⟩ ⟨y,hy⟩
  obtain ⟨xa, xb⟩ : x.a = 0 ∧ x.b = 0 := sub hx
  obtain ⟨ya, yb⟩ : y.a = 0 ∧ y.b = 0 := sub hy
  apply Subtype.ext
  change x * y = y * x
  ext <;> simp [xa, xb, ya, yb, add_comm]

theorem pow_a (x : G) (n : ℕ) : (x ^ n).a = n * x.a := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih, add_mul]

end G
end Bergman
