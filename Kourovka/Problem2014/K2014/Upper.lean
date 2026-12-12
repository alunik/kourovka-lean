import K2014.Laws

/-!
The two class-two test groups, given by the same coordinate construction.
For H the correction takes values in ℤ/9 directly. For D the input coordinates
live in ℤ/3, and the correction is sent to ℤ/9 by multiplication by three.
-/

namespace K2014.Model

class Coeff (R : Type) [CommRing R] where
  corr : R →+ ZMod 9
  nine : (9 : R) = 0

open Coeff

@[ext] structure U (R : Type) where
  a : R
  b : R
  c : ZMod 9
  deriving DecidableEq

namespace U

variable {R : Type} [CommRing R] [Coeff R]

instance : Mul (U R) where
  mul x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c + corr (x.a * y.b)⟩

instance : Inv (U R) where
  inv x := ⟨-x.a, -x.b, -x.c + corr (x.a * x.b)⟩

instance : One (U R) := ⟨⟨0, 0, 0⟩⟩

theorem mul_def (x y : U R) :
    x * y = ⟨x.a + y.a, x.b + y.b, x.c + y.c + corr (x.a * y.b)⟩ := rfl

theorem inv_def (x : U R) :
    x⁻¹ = ⟨-x.a, -x.b, -x.c + corr (x.a * x.b)⟩ := rfl

omit [Coeff R] in
theorem one_def : (1 : U R) = ⟨0, 0, 0⟩ := rfl

instance : Group (U R) where
  one_mul x := by apply U.ext <;> simp [mul_def, one_def]
  mul_one x := by apply U.ext <;> simp [mul_def, one_def]
  inv_mul_cancel x := by
    apply U.ext <;> simp [mul_def, inv_def, one_def]
  mul_assoc x y z := by
    apply U.ext <;> simp [mul_def, add_mul, mul_add] <;> ring

theorem cube_eq (x : U R) :
    x ^ 3 = ⟨3 * x.a, 3 * x.b, 3 * x.c + 3 * corr (x.a * x.b)⟩ := by
  rw [pow_succ, pow_two]
  apply U.ext <;> simp [mul_def, add_mul] <;> ring

theorem cm_eq (x y : U R) :
    cm x y = ⟨0, 0, corr (x.a * y.b) - corr (y.a * x.b)⟩ := by
  apply U.ext <;> simp [cm, mul_def, inv_def, add_mul]
  ring

theorem central (c : ZMod 9) (x : U R) : Commute (⟨0, 0, c⟩ : U R) x := by
  apply U.ext <;> simp [mul_def]
  ring

theorem tr_eq (x y z : U R) : tr x y z = 1 := by
  simp [tr, cm_eq, one_def]

theorem corr_three (r : R) : corr (3 * r) = 3 * corr r := by
  rw [show 3 * r = r + r + r by ring, map_add, map_add]
  ring

theorem nine_eq (x : U R) : x ^ 9 = 1 := by
  rw [show 9 = 3 * 3 from rfl, pow_mul, cube_eq, cube_eq, one_def]
  have h (r : R) : 3 * (3 * r) = 0 := by
    rw [← mul_assoc, show (3 : R) * 3 = 9 by ring, nine, zero_mul]
  have k (r : ZMod 9) : 3 * (3 * r) = 0 := by
    rw [← mul_assoc, show (3 : ZMod 9) * 3 = 0 by decide, zero_mul]
  apply U.ext
  · exact h _
  · exact h _
  · change 3 * (3 * x.c + 3 * corr (x.a * x.b)) +
        3 * corr (3 * x.a * (3 * x.b)) = 0
    rw [mul_add, k, k, mul_assoc, corr_three, k, zero_add, zero_add]

theorem laws : Laws (U R) where
  ninth := nine_eq
  met x y z w := by rw [cm_eq]; exact central _ _
  cube x y := by
    rw [cube_eq, cm_eq, cm_eq, cube_eq]
    simp only [mul_zero, map_zero, add_zero, U.mk.injEq, true_and]
    rw [mul_assoc, mul_left_comm y.a, corr_three, corr_three, mul_sub]
  cubeCent x y z := by
    rw [cm_eq, cube_eq]
    simp only [mul_zero]
    exact central _ _
  cent x y z w := by rw [tr_eq]; exact Commute.one_left _
  exp x y z := by rw [tr_eq, one_pow]
  mul x y z w := by simp only [tr_eq, one_mul]
  swap x y z := by simp only [tr_eq, inv_one]
  rot x y z := by simp only [tr_eq]

end U

instance : Coeff (ZMod 9) where
  corr := AddMonoidHom.id _
  nine := by decide

def scale3 (r : ZMod 3) : ZMod 9 := 3 * (r.val : ZMod 9)

instance : Coeff (ZMod 3) where
  corr := {
    toFun := scale3
    map_zero' := by decide
    map_add' := by
      intro x y
      fin_cases x <;> fin_cases y <;> decide }
  nine := by decide

abbrev H := U (ZMod 9)
abbrev D := U (ZMod 3)

theorem d_cube (x : D) : x ^ 3 = (⟨0, 0, 3 * x.c⟩ : D) := by
  have h (r : ZMod 3) : 3 * corr r = 0 := by fin_cases r <;> decide
  rw [U.cube_eq, show (3 : ZMod 3) = 0 by decide, zero_mul, zero_mul, h, add_zero]

theorem d_cube_mul (x y : D) : (x * y) ^ 3 = x ^ 3 * y ^ 3 := by
  have h (r : ZMod 3) : 3 * corr r = 0 := by fin_cases r <;> decide
  rw [d_cube, d_cube, d_cube, U.mul_def, U.mul_def]
  simp [mul_add, h]

end K2014.Model
