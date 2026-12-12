import K1810.Defs
set_option autoImplicit false
namespace K1810

def factor (T : Type) [Group T] {I : Type} (i : I) : Subgroup (I → T) where
  carrier := {f | ∀ j, j ≠ i → f j = 1}
  one_mem' := by intro j _; rfl
  mul_mem' := by
    intro f g hf hg j hj
    change f j * g j = 1
    rw [hf j hj, hg j hj, mul_one]
  inv_mem' := by
    intro f hf j hj
    change (f j)⁻¹ = 1
    rw [hf j hj, inv_one]

abbrev axis (T : Type) [Group T] {I : Type} (i : I) := factor T i

variable {T I : Type} [Group T]

theorem mem_factor (f : I → T) (i : I) :
    f ∈ factor T i ↔ ∀ j, j ≠ i → f j = 1 := Iff.rfl

theorem mem_axis (f : I → T) (i : I) :
    f ∈ axis T i ↔ ∀ j, j ≠ i → f j = 1 := Iff.rfl

end K1810
