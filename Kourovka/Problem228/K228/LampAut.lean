import Mathlib.Algebra.Order.Hom.Monoid

namespace K228

variable {X : Type*} [Preorder X] [Add X]

/-- Ordered additive automorphisms with composition acting on the left. -/
instance orderedAddAutGroup : Group (X ≃+o X) where
  one := OrderAddMonoidIso.refl X
  mul f g := g.trans f
  inv f := f.symm
  one_mul _ := rfl
  mul_one _ := rfl
  mul_assoc _ _ _ := rfl
  inv_mul_cancel f := OrderAddMonoidIso.ext fun x => f.symm_apply_apply x

@[simp] theorem ordAut_one_apply (x : X) : (1 : X ≃+o X) x = x := rfl
@[simp] theorem ordAut_mul_apply (f g : X ≃+o X) (x : X) : (f * g) x = f (g x) := rfl
@[simp] theorem ordAut_inv_apply (f : X ≃+o X) (x : X) : (f⁻¹) x = f.symm x := rfl

end K228
