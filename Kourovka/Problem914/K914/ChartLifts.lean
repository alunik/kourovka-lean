import K914.ChartBase

set_option autoImplicit false

namespace K914.PairChart

variable {G : Type*} [Group G] {A B : Subgroup G}
  {R : Type*} [NonUnitalCommRing R] (C : PairChart A B R)

theorem a_inj : Function.Injective C.a := by
  intro x y h
  refine sub_eq_zero.mp (C.ann (x - y) fun z => ?_)
  rw [sub_mul, sub_eq_zero]
  apply add_left_cancel (a := z)
  rw [← C.left_lift, ← C.left_lift, h]

theorem b_inj : Function.Injective C.b := by
  intro x y h
  refine sub_eq_zero.mp (C.ann (x - y) fun z => ?_)
  rw [sub_mul, sub_eq_zero]
  apply add_left_cancel (a := z)
  rw [← C.right_lift, ← C.right_lift, h]

end K914.PairChart
