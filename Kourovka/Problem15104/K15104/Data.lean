import Mathlib

/-! The finite group Q₈ ⋊ C₃. All finite calculations here are ordinary kernel reductions. -/
set_option autoImplicit false
namespace K15104
open scoped commutatorElement

inductive Q where
  | e | z | i | ni | j | nj | k | nk
  deriving DecidableEq

instance : Fintype Q := ⟨{.e, .z, .i, .ni, .j, .nj, .k, .nk}, by intro x; cases x <;> decide⟩

inductive C where
  | e | t | tt
  deriving DecidableEq

instance : Fintype C := ⟨{.e, .t, .tt}, by intro x; cases x <;> decide⟩

namespace Q

def neg : Q → Q
  | e => z | z => e | i => ni | ni => i | j => nj | nj => j | k => nk | nk => k

def leftI : Q → Q
  | e => i | z => ni | i => z | ni => e | j => k | nj => nk | k => nj | nk => j

def leftJ : Q → Q
  | e => j | z => nj | i => nk | ni => k | j => z | nj => e | k => i | nk => ni

def mul : Q → Q → Q
  | e, b => b
  | z, b => neg b
  | i, b => leftI b
  | ni, b => neg (leftI b)
  | j, b => leftJ b
  | nj, b => neg (leftJ b)
  | k, b => leftI (leftJ b)
  | nk, b => neg (leftI (leftJ b))

def inv : Q → Q
  | e => e | z => z | a => neg a

def rot : Q → Q
  | e => e | z => z | i => j | j => k | k => i | ni => nj | nj => nk | nk => ni

def act : C → Q → Q
  | .e, a => a | .t, a => rot a | .tt, a => rot (rot a)

set_option maxHeartbeats 2000000 in
theorem assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c) := by decide +kernel

theorem act_mul : ∀ r a b, act r (mul a b) = mul (act r a) (act r b) := by decide +kernel

end Q

namespace C

def add : C → C → C
  | e, a => a
  | t, e => t | t, t => tt | t, tt => e
  | tt, e => tt | tt, t => e | tt, tt => t

def neg : C → C
  | e => e | t => tt | tt => t

theorem assoc : ∀ a b c, add (add a b) c = add a (add b c) := by decide +kernel

theorem act_add : ∀ r s a, Q.act (add r s) a = Q.act r (Q.act s a) := by decide +kernel

end C

@[ext] structure H where
  q : Q
  r : C
  deriving DecidableEq, Fintype

namespace H

instance : One H := ⟨⟨.e, .e⟩⟩
instance : Mul H := ⟨fun a b => ⟨Q.mul a.q (Q.act a.r b.q), C.add a.r b.r⟩⟩
instance : Inv H := ⟨fun a => ⟨Q.act (C.neg a.r) (Q.inv a.q), C.neg a.r⟩⟩

instance : Group H where
  mul_assoc := by
    intro a b c
    apply H.ext
    · change Q.mul (Q.mul a.q (Q.act a.r b.q)) (Q.act (C.add a.r b.r) c.q) =
        Q.mul a.q (Q.act a.r (Q.mul b.q (Q.act b.r c.q)))
      rw [Q.assoc, C.act_add, Q.act_mul]
    · exact C.assoc _ _ _
  one_mul := by decide +kernel
  mul_one := by decide +kernel
  inv_mul_cancel := by decide +kernel

def z : H := ⟨.z, .e⟩
def t : H := ⟨.e, .t⟩
def i : H := ⟨.i, .e⟩

theorem central : ∀ a : H, z * a = a * z := by decide +kernel
theorem zz : z * z = 1 := by rfl
theorem z_ne : z ≠ 1 := by decide
theorem z_inv : z⁻¹ = z := by rfl

end H

variable {G : Type*} [Group G]

def innerWord (x y : G) := ⁅x ^ (4 : ℕ), y⁆
def word (x y : G) := ⁅innerWord x y, x * innerWord x y * x⁻¹⁆

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem dichotomy : ∀ a b : H, innerWord a b = 1 ∨ word a b = H.z := by
  decide +kernel

theorem sample : word H.t H.i = H.z := by decide +kernel

end K15104
