import Mathlib

/-! Coordinate translations and shears for Kourovka 21.118. -/

set_option autoImplicit false

namespace K21118

abbrev F := FreeGroup Bool
abbrev Index := Set (F → ℕ)
abbrev Space := (Index → ℤ) × F
abbrev Witness := Equiv.Perm Space

noncomputable section

open scoped Classical

def delta (i : Index) : Index → ℤ := fun k => if k = i then 1 else 0

def shift (i : Index) : Witness where
  toFun p := (p.1 + delta i, p.2)
  invFun p := (p.1 - delta i, p.2)
  left_inv p := by simp
  right_inv p := by simp

def shear (i : Index) (c : F) : Witness where
  toFun p := (p.1, (c ^ (p.1 i)) * p.2)
  invFun p := (p.1, (c ^ (p.1 i))⁻¹ * p.2)
  left_inv p := by simp
  right_inv p := by simp

def leftAction : F →* Witness where
  toFun c :=
    { toFun := fun p => (p.1, c * p.2)
      invFun := fun p => (p.1, c⁻¹ * p.2)
      left_inv := by intro p; simp
      right_inv := by intro p; simp }
  map_one' := by
    apply Equiv.ext
    intro p
    change (p.1, (1 : F) * p.2) = p
    simp
  map_mul' a b := by
    apply Equiv.ext
    intro p
    change (p.1, (a * b) * p.2) = (p.1, a * (b * p.2))
    rw [mul_assoc]

theorem leftAction_injective : Function.Injective leftAction := by
  intro a b h
  have he := congrArg (fun f : Witness => (f (0, 1)).2) h
  change a * 1 = b * 1 at he
  simpa using he

/-- A difference of two shifts normally generates the full left action. -/
theorem shear_identity {i j : Index} (h : i ≠ j) (c : F) :
    shear i c * (shift i * (shift j)⁻¹) * (shear i c)⁻¹ *
      (shift i * (shift j)⁻¹)⁻¹ = leftAction c := by
  apply Equiv.ext
  rintro ⟨x, g⟩
  change ((x - delta i + delta j - delta j + delta i),
    c ^ ((x - delta i + delta j - delta j + delta i) i) *
      ((c ^ ((x - delta i + delta j) i))⁻¹ * g)) = (x, c * g)
  rw [add_sub_cancel_right, sub_add_cancel]
  simp only [Pi.add_apply, Pi.sub_apply, delta, ite_true, ite_eq_right h, add_zero]
  rw [← mul_assoc, ← zpow_sub, sub_sub_cancel, zpow_one]

end
end K21118
