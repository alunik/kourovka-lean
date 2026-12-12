import Cartesian.Basic
import Mathlib.Algebra.Group.ULift
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.FinCases

set_option autoImplicit false
universe u
namespace Cartesian
namespace Five

open Equiv Equiv.Perm

abbrev Sym := Perm (Fin 5)
abbrev Alt := alternatingGroup (Fin 5)

/-- The three-cycle and the double transposition on points numbered from zero. -/
def b : Sym := swap 0 1 * swap 1 2
def t : Sym := swap 0 1 * swap 3 4

lemma b_mem : b ∈ Alt := by
  rw [mem_alternatingGroup]
  simp (disch := decide) only [b, map_mul, sign_swap]
  decide

lemma t_mem : t ∈ Alt := by
  rw [mem_alternatingGroup]
  simp (disch := decide) only [t, map_mul, sign_swap]
  decide

lemma b_ne : b ≠ 1 := by
  intro h
  exact (by decide : b 0 ≠ 0) (congrArg (fun p : Sym => p 0) h)

lemma b_fixed : w t b = b := by
  ext i
  fin_cases i <;> rfl

end Five

/-- The degree-five alternating group supplies the required simple target. -/
theorem seed_exists : ∃ (S : Type u) (_ : Group S), IsSimpleGroup S ∧ Nonempty (Seed S) := by
  let S := ULift.{u} Five.Alt
  let e : S ≃* Five.Alt := MulEquiv.ulift
  let _ : IsSimpleGroup Five.Alt := alternatingGroup.isSimpleGroup (by simp)
  let b : S := ULift.up ⟨Five.b, Five.b_mem⟩
  let t : S := ULift.up ⟨Five.t, Five.t_mem⟩
  refine ⟨S, inferInstance, e.isSimpleGroup, ⟨⟨b, t, ?_, ?_⟩⟩⟩
  · intro h
    exact Five.b_ne (congrArg (fun x : S => (x.down : Five.Sym)) h)
  · apply e.injective
    exact Subtype.ext Five.b_fixed

end Cartesian
