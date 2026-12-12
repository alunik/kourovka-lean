import Mathlib

namespace Budkin

abbrev C := ZMod 3
abbrev F := ZMod 5
abbrev E := ZMod 11
abbrev J (n : ℕ) := C × ZMod (2 ^ n)

def adj {n : ℕ} (i j : J n) : Prop :=
  j = (i.1 + 1, i.2 + 1) ∨ i = (j.1 + 1, j.2 + 1)

instance {n : ℕ} (i j : J n) : Decidable (adj i j) := by unfold adj; infer_instance

@[ext] structure H where
  x : F
  y : F
  z : F
  deriving DecidableEq, Fintype

instance : Mul H where
  mul a b := ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩
instance : One H where
  one := ⟨0,0,0⟩
instance : Inv H where
  inv a := ⟨-a.x, -a.y, -a.z + a.x * a.y⟩

@[simp] theorem H.mul_x (a b : H) : (a * b).x = a.x + b.x := rfl
@[simp] theorem H.mul_y (a b : H) : (a * b).y = a.y + b.y := rfl
@[simp] theorem H.mul_z (a b : H) : (a * b).z = a.z + b.z + a.x * b.y := rfl
@[simp] theorem H.one_x : (1 : H).x = 0 := rfl
@[simp] theorem H.one_y : (1 : H).y = 0 := rfl
@[simp] theorem H.one_z : (1 : H).z = 0 := rfl

instance : Group H where
  mul_assoc a b c := by apply H.ext <;> simp <;> ring
  one_mul a := by apply H.ext <;> simp
  mul_one a := by apply H.ext <;> simp
  inv_mul_cancel a := by change (H.mk (-a.x) (-a.y) (-a.z + a.x*a.y)) * a = 1; apply H.ext <;> simp

theorem hpow (x : H) : x ^ 5 = 1 := by
  have e : (5 : F) = 0 := by decide
  apply H.ext <;> simp [pow_succ] <;> ring_nf <;> simp [e, show (10 : F) = 0 by decide]

end Budkin
