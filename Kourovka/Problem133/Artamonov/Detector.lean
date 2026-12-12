import Artamonov.Statement

set_option autoImplicit false

namespace Artamonov

/- The six elements are 1, r, r², t, rt, r²t, with tr = r²t. -/
private inductive Triangle where
  | e | r | s | t | u | v

namespace Triangle

private def product : Triangle → Triangle → Triangle
  | e, x => x
  | r, e => r | r, r => s | r, s => e | r, t => u | r, u => v | r, v => t
  | s, e => s | s, r => e | s, s => r | s, t => v | s, u => t | s, v => u
  | t, e => t | t, r => v | t, s => u | t, t => e | t, u => s | t, v => r
  | u, e => u | u, r => t | u, s => v | u, t => r | u, u => e | u, v => s
  | v, e => v | v, r => u | v, s => t | v, t => s | v, u => r | v, v => e

private def inverse : Triangle → Triangle
  | r => s
  | s => r
  | x => x

private instance : Group Triangle where
  one := e
  mul := product
  inv := inverse
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  inv_mul_cancel x := by cases x <;> rfl
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl

private def rotation : Triangle → Bool
  | e | r | s => true
  | _ => false

private theorem commutator_rotation (x y : Triangle) :
    rotation (x * y * x⁻¹ * y⁻¹) = true := by
  cases x <;> cases y <;> rfl

private theorem rotations_commute (x y : Triangle)
    (hx : rotation x = true) (hy : rotation y = true) : Commute x y := by
  cases x <;> cases y <;> simp only [rotation, Bool.false_eq_true] at hx hy <;> rfl

private theorem laws : M Triangle := by
  constructor
  · intro x
    cases x <;> rfl
  · intro x y z w
    exact rotations_commute _ _ (commutator_rotation x y) (commutator_rotation z w)

end Triangle

/-- A reflection and a rotation in the symmetry group of a triangle
detect the nontrivial fourth power of the commutator. -/
theorem detector : ∃ (D : Type) (_ : Group D),
    M D ∧ ∃ a b : D, a ^ 3 = a ∧ (a * b * a⁻¹ * b⁻¹) ^ 4 ≠ 1 := by
  refine ⟨Triangle, inferInstance, Triangle.laws, Triangle.t, Triangle.r, rfl, ?_⟩
  change Triangle.r ≠ Triangle.e
  intro h
  cases h

end Artamonov
