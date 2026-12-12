import K914.ChartRing

set_option autoImplicit false
open scoped commutatorElement
noncomputable section
namespace K914.ChartAux
variable {G : Type*} [Group G] {A B : Subgroup G} [h : Setup A B]

variable {u u' : A} {v v' : B}
  (e : (v : G) * (u : G) = (u' : G) * (v' : G))

include e

theorem swap_lift :
    a (-(left A B u⁻¹ (comm u v))) = u⁻¹ * u' ∧
    b (-(left A B u⁻¹ (comm u v))) = v * v'⁻¹ := by
  apply lift_unique
  rw [val_neg, left_val, val_comm, commutatorElement_def]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  calc
    _ = (u : G)⁻¹ * ((v : G) * (u : G)) * (v : G)⁻¹ := by group
    _ = _ := by rw [e]; group

theorem swap_left :
    left A B u' - 1 = (left A B u - 1) * right A B v := by
  let x : Row A B := -(left A B u⁻¹ (comm u v))
  have he : u' = u * a x := by rw [show a x = u⁻¹ * u' from (swap_lift e).1, mul_inv_cancel_left]
  have hxx : left A B u x = -comm u v := by
    unfold x
    rw [map_neg]
    change -((left A B u * left A B u⁻¹) (comm u v)) = _
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  apply AddMonoid.End.ext
  intro y
  change left A B u' y - y = left A B u (right A B v y) - right A B v y
  rw [he, map_mul]
  change left A B u (left A B (a x) y) - y = _
  rw [left_lift, map_add, prod_symm, left_prod, hxx]
  have hn : prod y (-comm u v) = -(prod (comm u v) y) := by
    rw [prod_symm (comm u v)]
    exact map_neg (left A B (a y) - 1) _
  rw [hn, comm_prod, neg_neg]
  change left A B u y + (left A B u (right A B v y - y) - (right A B v y - y)) - y = _
  rw [map_sub]
  abel

theorem swap_linear :
    right A B v' * left A B u' = left A B u * right A B v := by
  rw [← (commute u' v').eq, (commute u v).eq]
  apply AddMonoid.End.ext
  intro y
  change left A B u' (right A B v' y) = right A B v (left A B u y)
  apply inj
  rw [left_val, right_val, right_val, left_val]
  calc
    _ = ((u' : G) * (v' : G)) * val y * ((u' : G) * (v' : G))⁻¹ := by group
    _ = _ := by rw [← e]; group

theorem swap_right :
    right A B v' - 1 = (right A B v - 1) * left A B u'⁻¹ := by
  have he : (right A B v' - 1) * left A B u' = right A B v - 1 := by
    rw [sub_mul, one_mul, swap_linear e]
    have hL := swap_left e
    rw [sub_mul, one_mul] at hL
    rw [sub_eq_iff_eq_add] at hL
    rw [hL]
    abel
  rw [← he, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

end K914.ChartAux

