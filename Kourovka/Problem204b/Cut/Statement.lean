import Mathlib

namespace Cut

/-- The generators of each cyclic subgroup form one conjugacy class up to inversion
    in the ambient group (Kourovka 20.4). -/
def IsCut (H : Type*) [Group H] : Prop :=
  ∀ x y : H, Subgroup.zpowers x = Subgroup.zpowers y → IsConj x y ∨ IsConj x y⁻¹

end Cut
