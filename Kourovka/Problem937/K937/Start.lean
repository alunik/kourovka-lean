import K937.Basic
namespace K937
open HahnSeries
noncomputable def start : DV where
  K := HahnSeries ℤ (ZMod 2)
  ch := ((HahnSeries.C : ZMod 2 →+* HahnSeries ℤ (ZMod 2)).charP_iff_charP 2).mp (by infer_instance)
  v := HahnSeries.order
  mul := by
    intro x y hx hy
    apply HahnSeries.order_mul_of_ne_zero
    exact mul_ne_zero (by simpa using hx) (by simpa using hy)
  add := by
    intro x y i hx hy
    by_cases h : x+y = 0
    · exact Or.inl h
    refine Or.inr ((le_order_iff_forall h).2 ?_)
    intro j hj
    have hx' : x.coeff j = 0 := by
      rcases hx with rfl | h'
      · simp
      · exact coeff_eq_zero_of_lt_order (hj.trans_le h')
    have hy' : y.coeff j = 0 := by
      rcases hy with rfl | h'
      · simp
      · exact coeff_eq_zero_of_lt_order (hj.trans_le h')
    simp [hx',hy']
  res := by
    intro x y hx hy he
    by_cases h : x+y = 0
    · exact Or.inl h
    refine Or.inr (show x.order + 1 ≤ (x+y).order from (le_order_iff_forall h).2 ?_)
    intro j hj
    by_cases hj' : j < x.order
    · rw [coeff_add, coeff_eq_zero_of_lt_order hj', coeff_eq_zero_of_lt_order (hj'.trans_eq he), add_zero]
    have hjx : j = x.order := by omega
    have hx' : x.coeff j ≠ 0 := by rw [hjx]; simpa using hx
    have hy' : y.coeff j ≠ 0 := by rw [hjx,he]; simpa using hy
    rw [coeff_add]
    generalize x.coeff j = a at *
    generalize y.coeff j = b at *
    revert hx' hy'
    exact (by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a+b=0) a b
  unif := ⟨single 1 1, single_ne_zero one_ne_zero, order_single one_ne_zero⟩
end K937
