import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Int.Even

/-! Separating the word with label (i,m) by reflections on two integer fibres. -/

namespace K1341.Marker

open FreeGroup (of lift_apply_of)

abbrev F := FreeGroup ℕ
abbrev Plane := ℤ × ℤ
abbrev Perm := Equiv.Perm Plane

def tail (i : ℕ) (m : ℤ) : F := of 0 ^ m * of (i + 2) * (of 0 ^ m)⁻¹
def word (i : ℕ) (m : ℤ) : F := of 1 * tail i m

def shift (t : ℤ) : Perm where
  toFun p := (p.1 + t, p.2)
  invFun p := (p.1 - t, p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

def vert (t : ℤ) : Perm where
  toFun p := (p.1, if p.1 = 0 then p.2 + t else p.2)
  invFun p := (p.1, if p.1 = 0 then p.2 - t else p.2)
  left_inv := by rintro ⟨x,y⟩; by_cases h : x = 0 <;> simp [h]
  right_inv := by rintro ⟨x,y⟩; by_cases h : x = 0 <;> simp [h]

def shiftHom : Multiplicative ℤ →* Perm where
  toFun t := shift t.toAdd
  map_one' := by ext p <;> simp [shift]
  map_mul' t u := by
    ext p <;> simp [shift, add_comm, add_left_comm]

def vertHom : Multiplicative ℤ →* Perm where
  toFun t := vert t.toAdd
  map_one' := by ext p <;> simp [vert]
  map_mul' t u := by
    ext p <;> by_cases h : p.1 = 0 <;>
      simp [vert, h, add_comm, add_left_comm]

theorem shift_pow (m : ℤ) : shift 1 ^ m = shift m := by
  change (shiftHom (Multiplicative.ofAdd 1)) ^ m = _
  rw [← map_zpow]
  change shift ((Multiplicative.ofAdd (1 : ℤ)) ^ m).toAdd = _
  simp

theorem vert_pow (m : ℤ) : vert (-1) ^ m = vert (-m) := by
  change (vertHom (Multiplicative.ofAdd (-1))) ^ m = _
  rw [← map_zpow]
  change vert ((Multiplicative.ofAdd (-1 : ℤ)) ^ m).toAdd = _
  simp

def reflectAt (d t : ℤ) : Perm where
  toFun p := (p.1, if p.1 = d then t - p.2 else p.2)
  invFun p := (p.1, if p.1 = d then t - p.2 else p.2)
  left_inv := by rintro ⟨x,y⟩; by_cases h : x = d <;> simp [h]
  right_inv := by rintro ⟨x,y⟩; by_cases h : x = d <;> simp [h]

def test (i : ℕ) (m : ℤ) : F →* Perm :=
  FreeGroup.lift fun
    | 0 => shift 1
    | 1 => reflectAt 0 0
    | j + 2 => if j = i then reflectAt (-m) 1 else 1

theorem test_word (i : ℕ) (m : ℤ) (j : ℕ) (n : ℤ) :
    test i m (word j n) = reflectAt 0 0 *
      (shift n * (if j = i then reflectAt (-m) 1 else 1) * (shift n)⁻¹) := by
  simp only [word, tail, test, map_mul, map_inv, map_zpow, lift_apply_of]
  rw [shift_pow]

theorem test_hit (i : ℕ) (m : ℤ) : test i m (word i m) = vert (-1) := by
  rw [test_word, ite_eq_left rfl]
  apply Equiv.ext
  rintro ⟨x,y⟩
  change (x - m + m, if x - m + m = 0 then
      0 - (if x - m = -m then 1 - y else y)
    else (if x - m = -m then 1 - y else y)) =
    (x, if x = 0 then y + (-1) else y)
  apply Prod.ext
  · exact sub_add_cancel x m
  · simp only
    split_ifs <;> omega

theorem test_hit_pow (i : ℕ) (m z : ℤ) :
    (test i m (word i m) ^ z) (0,0) = (0,-z) := by
  rw [test_hit, vert_pow]
  simp [vert]

theorem test_miss (i : ℕ) (m : ℤ) (j : ℕ) (n : ℤ)
    (h : j = i → n ≠ m) : test i m (word j n) ^ 2 = 1 := by
  rw [test_word, sq]
  by_cases hj : j = i
  · have hn := h hj
    rw [ite_eq_left hj]
    apply Equiv.ext
    rintro ⟨x,y⟩
    simp [shift, reflectAt]
    split_ifs <;> omega
  · rw [ite_eq_right hj, mul_one, mul_inv_cancel, mul_one]
    apply Equiv.ext
    rintro ⟨x,y⟩
    by_cases hx : x = 0 <;> simp [reflectAt, hx]

end K1341.Marker
