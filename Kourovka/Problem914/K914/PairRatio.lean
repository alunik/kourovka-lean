import K914.PairMixed
import Mathlib.Tactic.Group

/-! # Comparing two swaps with the same multiplier -/
set_option autoImplicit false

namespace K914.PairChart
open scoped commutatorElement
open PairOps

variable {G : Type*} [Group G] {A B : Subgroup G}
  {R : Type*} [NonUnitalCommRing R] (P : PairChart A B R)
  {π : Set ℕ} {u u' z z' : A} {v v' w e : B}

theorem ratio_swap (hs : (v:G)*u = (u':G)*v') (ht : (v:G)*z = (z':G)*w) :
    (v':G) * (u⁻¹ * z : A) = ((u'⁻¹ * z' : A) : G) * w := by
  have hv' : (v':G) = (u':G)⁻¹ * v * u := by rw [mul_assoc,hs,inv_mul_cancel_left]
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inv, hv']
  calc
    _ = (u':G)⁻¹ * ((v:G)*z) := by group
    _ = _ := by rw [ht, mul_assoc]

include P

theorem comm_ratio (hs : (v:G)*u = (u':G)*v') (ht : (v:G)*z = (z':G)*w)
    (he : (u:G)⁻¹*z = (u':G)⁻¹*z') : Commute ((u:G)⁻¹*z) (v:G) := by
  have he' : u⁻¹ * z = u'⁻¹ * z' := Subtype.ext he
  have hs' := P.swap_left (ratio_swap hs ht)
  rw [← he'] at hs'
  have he0 : (P.left (u⁻¹*z)-1) * (P.right v' - 1) = 0 := by
    rw [mul_sub, mul_one, ← hs', sub_self]
  have hm : (P.left (u⁻¹*z)-1) * (P.right v - 1) = 0 := by
    have h := congrArg (· * P.left u') he0
    rw [P.swap_right hs, mul_assoc, mul_assoc, ← map_mul,
      inv_mul_cancel, map_one, mul_one, zero_mul] at h
    exact h
  have hzero : P.comm (u⁻¹*z) v = 0 := by
    apply P.ann
    intro y
    rw [P.comm_mul, hm]
    exact neg_zero
  apply commutatorElement_eq_one_iff_commute.mp
  change ⁅((u⁻¹*z : A) : G),(v:G)⁆ = 1
  rw [← P.comm_val, hzero]
  exact map_one P.emb

theorem ratio_pi (hA : ∀ a ∈ A, IsOfFinOrder a)
    (hAC : ∀ x ∈ A, ∀ y ∈ A, Commute x y)
    (hs : (v:G)*u = (u':G)*v') (ht : (v:G)*z = (z':G)*w)
    (hv : PiElem π (v:G)) (hd : PiElem π ((u:G)⁻¹*z)) :
    PiElem π ((u':G)⁻¹*z') := by
  have hx := P.pi_comm hA (u := u⁻¹*z) hd hv
  have hy : PiElem π ⁅((u⁻¹*z : A) : G), (v':G)⁆ := by
    apply (P.comm_supported hA _ _).mpr
    rw [P.swap_right hs, ← mul_assoc]
    exact ((P.comm_supported hA _ _).mp hx).mul_right _
  have ht' := (P.swap_pi_iff hA (ratio_swap hs ht)).mp hy
  have hh : PiElem π (((u⁻¹*z : A) : G) * (((u⁻¹*z : A) : G)⁻¹ * (u'⁻¹*z' : A))) :=
    hd.mul ht' (hAC _ (u⁻¹*z).property _ ((u⁻¹*z)⁻¹ * (u'⁻¹*z')).property)
  rw [mul_inv_cancel_left] at hh
  exact hh

theorem twist (hA : ∀ a ∈ A, IsOfFinOrder a)
    (hBC : ∀ x ∈ B, ∀ y ∈ B, Commute x y)
    (hs : (v:G)*u = (u':G)*v') (ht : (v:G)*z = (z':G)*w)
    (hd : PiElem π ((u:G)⁻¹*z)) (he : PiElem π (e:G)) :
    PiElem π ⁅(u':G)⁻¹*z',(e:G)⁆ := by
  have hc : Commute v' e := Subtype.ext (hBC _ v'.property _ e.property).eq
  have hc' : Commute (P.right v') (P.right e - 1) :=
    (hc.map P.right).sub_right (Commute.one_right _)
  have hx := P.pi_comm hA (u := u⁻¹*z) hd he
  apply (P.comm_supported hA (u'⁻¹*z') e).mpr
  rw [P.swap_left (ratio_swap hs ht), mul_assoc, hc'.eq, ← mul_assoc]
  exact ((P.comm_supported hA _ _).mp hx).mul_right _

end K914.PairChart
