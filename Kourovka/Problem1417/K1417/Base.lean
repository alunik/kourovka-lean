import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.Tactic.Group

/-! The rank parameter counts the generators in addition to x, y and z. -/
namespace K1417
open scoped commutatorElement

abbrev F (n : ℕ) := FreeGroup (Fin (n+3))

/-- The cosets of every word modulo the second derived subgroup are fixed. -/
def K (n : ℕ) : Subgroup (MulAut (F n)) where
  carrier := {g | ∀ w : F n, w⁻¹ * g w ∈ Subgroup.derivedSeries (F n) 2}
  one_mem' w := by simp
  mul_mem' {g h} hg hh w := by
    have hm := (Subgroup.derivedSeries (F n) 2).mul_mem (hh w) (hg (h w))
    simpa only [← mul_assoc, mul_inv_cancel_right, MulAut.mul_apply] using hm
  inv_mem' {g} hg w := by
    have hm := (Subgroup.derivedSeries (F n) 2).inv_mem (hg (g⁻¹ w))
    simpa using hm

def X (n : ℕ) : F n := FreeGroup.of ⟨0, by omega⟩
def Y (n : ℕ) : F n := FreeGroup.of ⟨1, by omega⟩
def Z (n : ℕ) : F n := FreeGroup.of ⟨2, by omega⟩
def u (n d : ℕ) : F n := Y n ^ d * Z n * (Y n ^ d)⁻¹ * (Z n)⁻¹
def tailWord (n m : ℕ) : F n := ⁅u n 1, u n (m+2)⁆

end K1417
