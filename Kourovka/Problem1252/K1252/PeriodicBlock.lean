import K1252.Periodic
import K1252.FiberPerm

/-! Transport the periodic-label result to lexicographically ordered permutations. -/

set_option autoImplicit false
noncomputable section
namespace K1252
open K1252.Fiber

variable {B : Type} [LinearOrder B] {P : Perm B → Prop}

/-- One more integer coordinate before an action from P. -/
def IsIntBlock (P : Perm B → Prop) (g : Perm (ℤ ×ₗ B)) : Prop :=
  ∃ w : Wreath ℤ (Perm B), (∀ z, P (w.label z)) ∧ assemble w = g

theorem IsIntBlock.mk (w : Wreath ℤ (Perm B)) (h : ∀ z, P (w.label z)) :
    IsIntBlock P (assemble w) := ⟨w, h, rfl⟩

theorem ReverseOn.run_block (hP : ReverseOn P) {ι : Type} [Finite ι] {T S : ι → Term ι}
    (h : Split T S) (Y : ι → Perm ℤ) (a : ℤ × ι → Perm B) (ha : ∀ e, P (a e)) :
    run T (run S (block Y a)) = block Y a := by
  rw [Fiber.run_block, Fiber.run_block, Periodic.base_reverse h Y, Periodic.reverse_labels hP h Y a ha]

theorem ReverseOn.block (hP : ReverseOn P) : ReverseOn (IsIntBlock P) := by
  intro ι _ T S h y hy
  choose w hw he using (show ∀ i, ∃ w : Wreath ℤ (Perm B),
      (∀ z, P (w.label z)) ∧ assemble w = y i from hy)
  let Y := fun i => (w i).base
  let a := fun e : ℤ × ι => (w e.2).label e.1
  have heq : Fiber.block Y a = y := funext he
  rw [← heq]
  exact hP.run_block h Y a fun e => hw e.2 e.1

end K1252

