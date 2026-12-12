import Bergman.Base

/-!
The last negative letter of a reduced word can be detected without a normal-form
theorem. Lift the free action on columns to a product with an optional index.
A forward step swaps "none" and its own index exactly when landing at 1.
-/
set_option autoImplicit false
noncomputable section
namespace Bergman
open FreeGroup (of)
abbrev Γ := FreeGroup ℕ

/-- An induction principle following successive left multiplication. -/
theorem walk (P : Γ → Prop) (base : P 1)
    (pos : ∀ n g, P g → P (of n * g)) (neg : ∀ n g, P g → P ((of n)⁻¹ * g)) :
    ∀ g, P g := by
  have aux : ∀ k g : Γ, P g → P (k * g) := by
    intro k
    induction k using FreeGroup.induction_on with
    | one => simp
    | of n => exact pos n
    | inv_of n _ => exact neg n
    | mul a b ha hb => intro g hg; rw [mul_assoc]; exact ha _ (hb _ hg)
  intro k
  simpa using aux k 1 base

private def flip (n : ℕ) (g : Γ) : Equiv.Perm (Option ℕ) := by
  classical
  exact if g = 1 then Equiv.swap none (some n) else 1

private def step (n : ℕ) : Equiv.Perm (Γ × Option ℕ) where
  toFun p := (of n * p.1, flip n (of n * p.1) p.2)
  invFun p := ((of n)⁻¹ * p.1, (flip n p.1).symm p.2)
  left_inv := by rintro ⟨g,c⟩; simp
  right_inv := by rintro ⟨g,c⟩; simp

private def run (g : Γ) := (FreeGroup.lift step g) (1, none)

private theorem run_step (n : ℕ) (g : Γ) :
    run (of n * g) = step n (run g) := by
  rw [run, map_mul, FreeGroup.lift_apply_of, Equiv.Perm.mul_apply]
  rfl

private theorem fst_run : ∀ g : Γ, (run g).1 = g := by
  apply walk
  · simp [run]
  · intro n g ih
    rw [run_step]
    exact congrArg (of n * ·) ih
  · intro n g ih
    have e := run_step n ((of n)⁻¹ * g)
    rw [mul_inv_cancel_left] at e
    rw [e] at ih
    change of n * (run ((of n)⁻¹ * g)).1 = g at ih
    exact (eq_inv_mul_iff_mul_eq).mpr ih

def colour (g : Γ) := (run g).2

theorem colour_one : colour 1 = none := by simp [colour, run]

theorem colour_step (n : ℕ) (g : Γ) (h : of n * g ≠ 1) :
    colour (of n * g) = colour g := by
  unfold colour
  rw [run_step]
  change flip n (of n * (run g).1) (run g).2 = _
  rw [fst_run]
  simp [flip, h]

theorem colour_back (n : ℕ) (g : Γ) (h : of n * g = 1) :
    colour g = some n := by
  have e : colour (of n * g) = flip n (of n * g) (colour g) := by
    unfold colour
    rw [run_step]
    change flip n (of n * (run g).1) (run g).2 = _
    rw [fst_run]
  rw [h, colour_one] at e
  apply (flip n 1).injective
  rw [← e]
  simp [flip]

end Bergman
