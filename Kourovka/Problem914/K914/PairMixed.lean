import K914.PairSupport

/-! # Prime support of mixed commutators and coordinate changes -/

set_option autoImplicit false
namespace K914.PairChart
open scoped commutatorElement
open PairOps

variable {G : Type*} [Group G] {A B : Subgroup G}
  {R : Type*} [NonUnitalCommRing R] (P : PairChart A B R)
  {π : Set ℕ} {u u' : A} {v v' : B} {x : R}

include P

/-- The annihilator is zero, so products with arbitrary elements detect all
primes in the additive order of a ring element. -/
theorem mulLeft_supported (hx : IsOfFinAddOrder x) :
    AddPi π x ↔ Supported π (AddMonoid.End.mulLeft x) := by
  refine ⟨fun h y => h.map (AddMonoid.End.mulRight y), ?_⟩
  intro h
  rw [addPi_iff, ← primary_compl_eq_one_iff π (show IsOfFinOrder (Multiplicative.ofAdd x) from hx)]
  let z := primary πᶜ (Multiplicative.ofAdd x)
  change z.toAdd = 0
  apply P.ann
  intro y
  have hzc : AddPi πᶜ z.toAdd := (addPi_iff _ _).mpr (primary_piElem πᶜ (Multiplicative.ofAdd x))
  have hzy : AddPi π (z.toAdd * y) := by
    obtain ⟨n, hn⟩ := primary_pow πᶜ (Multiplicative.ofAdd x)
    have hz : z.toAdd = n • x := congrArg Multiplicative.toAdd hn
    rw [hz]
    change AddPi π ((AddMonoid.End.mulRight y) (n • x))
    rw [map_nsmul]
    exact (h y).nsmul n
  exact ((addPi_iff _ _).mp hzy).eq_one_of_disjoint
    ((addPi_iff _ _).mp (hzc.map (AddMonoid.End.mulRight y))) disjoint_compl_right

theorem mixed_eq (u : A) (v : B) :
    (P.left u - 1) * (P.right v - 1) = - AddMonoid.End.mulLeft (P.comm u v) := by
  apply AddMonoid.End.ext
  intro x
  change _ = -(P.comm u v * x)
  rw [P.comm_mul, neg_neg]

theorem comm_supported (hA : ∀ a ∈ A, IsOfFinOrder a) (u : A) (v : B) :
    PiElem π ⁅(u:G),(v:G)⁆ ↔ Supported π ((P.left u - 1) * (P.right v - 1)) := by
  rw [P.comm_pi_iff, P.mulLeft_supported (P.pi_left_torsion hA _).1, P.mixed_eq]
  exact ⟨fun h => h.neg, fun h => by simpa only [neg_neg] using h.neg⟩

theorem mixed_nilpotent (hA : ∀ a ∈ A, IsOfFinOrder a) (u : A) (v : B) :
    ∃ k : ℕ, ((P.left u - 1) * (P.right v - 1)) ^ k = 0 := by
  obtain ⟨k, _, hk⟩ := (P.pi_left_torsion hA (P.comm u v)).2.1
  have hpow : (AddMonoid.End.mulLeft (P.comm u v))^k = 0 := by
    apply AddMonoid.End.ext
    exact hk
  exact ⟨k, by rw [P.mixed_eq, neg_pow, hpow, mul_zero]⟩

theorem left_pow_order (u : A) : P.left u ^ orderOf (u:G) = 1 := by
  have h : u ^ orderOf (u:G) = 1 := by
    apply Subtype.ext
    rw [Subgroup.coe_pow, pow_orderOf_eq_one, Subgroup.coe_one]
  rw [← map_pow, h, map_one]

theorem right_pow_order (v : B) : P.right v ^ orderOf (v:G) = 1 := by
  have h : v ^ orderOf (v:G) = 1 := by
    apply Subtype.ext
    rw [Subgroup.coe_pow, pow_orderOf_eq_one, Subgroup.coe_one]
  rw [← map_pow, h, map_one]

theorem pi_comm (hA : ∀ a ∈ A, IsOfFinOrder a) (hu : PiElem π (u:G)) (hv : PiElem π (v:G)) :
    PiElem π ⁅(u:G),(v:G)⁆ :=
  (P.comm_supported hA u v).mpr
    (supported_mixed hu.1.orderOf_pos hu.2 (P.left_pow_order u)
      hv.1.orderOf_pos hv.2 (P.right_pow_order v) (P.commute u v) (P.mixed_nilpotent hA u v))

theorem comm_disp_iff (u : A) (v : B) :
    PiElem π ⁅(u:G),(v:G)⁆ ↔ AddPi π (-(P.left u⁻¹ (P.comm u v))) := by
  rw [P.comm_pi_iff]
  refine ⟨fun h => (h.map _).neg, ?_⟩
  intro h
  have h' := h.neg.map (P.left u)
  rw [neg_neg] at h'
  change AddPi π ((P.left u * P.left u⁻¹) (P.comm u v)) at h'
  rwa [← map_mul, mul_inv_cancel, map_one, AddMonoid.End.one_apply] at h'

theorem swap_pi_iff (hA : ∀ a ∈ A, IsOfFinOrder a) (h : (v:G) * u = (u':G) * v') :
    PiElem π ⁅(u:G),(v:G)⁆ ↔ PiElem π ((u:G)⁻¹ * u') := by
  rw [P.comm_disp_iff u v, ← P.pi_left_iff hA, (P.swap_lift h).1,
    Subgroup.coe_mul, Subgroup.coe_inv]

theorem swap_right_pi_iff (hB : ∀ b ∈ B, IsOfFinOrder b) (h : (v:G) * u = (u':G) * v') :
    PiElem π ⁅(u:G),(v:G)⁆ ↔ PiElem π ((v:G) * (v':G)⁻¹) := by
  rw [P.comm_disp_iff u v, ← P.pi_right_iff hB, (P.swap_lift h).2,
    Subgroup.coe_mul, Subgroup.coe_inv]

/-- A π-displacement fixed by the projected π-operator must vanish on the
complement. This needs no global exponent bound. -/
theorem pi_fixed_disp (hA : ∀ a ∈ A, IsOfFinOrder a) (h : (v:G) * u = (u':G) * v')
    (hv : PiElem π (v:G)) (hfix : PiElem π ⁅(u:G)⁻¹ * u',(v:G)⁆) :
    PiElem π ((u:G)⁻¹ * u') := by
  have he : P.left u * (P.left (u⁻¹ * u') - 1) = (P.left u - 1) * (P.right v - 1) := by
    rw [P.disp_eq h, ← mul_assoc, mul_sub (P.left u) 1 (P.left u⁻¹),
      ← map_mul, mul_inv_cancel, map_one, mul_one]
  have hc : Commute (P.left u - 1) (P.right v - 1) :=
    ((P.commute u v).sub_left (Commute.one_left _)).sub_right (Commute.one_right _)
  have hs := ((P.comm_supported hA (u⁻¹ * u') v).mp hfix).mul_left (P.left u)
  rw [← mul_assoc, he, hc.eq, mul_assoc, hc.eq] at hs
  apply (P.swap_pi_iff hA h).mp
  apply (P.comm_supported hA u v).mpr
  rw [hc.eq]
  exact drop_delta hv.1.orderOf_pos hv.2 (P.right_pow_order v) hs

theorem pi_comm_mul (hA : ∀ a ∈ A, IsOfFinOrder a)
    (hu : PiElem π ⁅(u:G),(v:G)⁆) (hu' : PiElem π ⁅(u':G),(v:G)⁆) :
    PiElem π ⁅(u:G)*u',(v:G)⁆ := by
  have h := (((P.comm_supported hA u' v).mp hu').mul_left (P.left u)).sub
      ((P.comm_supported hA u v).mp hu).neg
  apply (P.comm_supported hA (u*u') v).mpr
  rw [map_mul, show P.left u * P.left u' - 1 =
      P.left u * (P.left u' - 1) - -(P.left u - 1) by
        rw [mul_sub, mul_one, sub_neg_eq_add, sub_add_sub_cancel], sub_mul, mul_assoc, neg_mul]
  exact h

theorem pi_comm_inv (hA : ∀ a ∈ A, IsOfFinOrder a)
    (hu : PiElem π ⁅(u:G),(v:G)⁆) :
    PiElem π ⁅(u:G)⁻¹,(v:G)⁆ := by
  have h := (((P.comm_supported hA u v).mp hu).mul_left (P.left u⁻¹)).neg
  rw [← mul_assoc, mul_sub (P.left u⁻¹) (P.left u) 1, ← map_mul, inv_mul_cancel, map_one,
    mul_one, ← neg_mul, neg_sub] at h
  exact (P.comm_supported hA u⁻¹ v).mpr h

theorem pi_comm_congr (hA : ∀ a ∈ A, IsOfFinOrder a) (hv : PiElem π (v:G))
    (hd : PiElem π ((u:G)⁻¹ * u')) :
    PiElem π ⁅(u:G),(v:G)⁆ ↔ PiElem π ⁅(u':G),(v:G)⁆ := by
  have he := P.pi_comm hA (u := u⁻¹ * u') hd hv
  constructor
  · intro hu
    have h := P.pi_comm_mul hA hu he
    rwa [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left] at h
  · intro hu'
    have h := P.pi_comm_mul hA (u' := (u⁻¹ * u')⁻¹) hu' (P.pi_comm_inv hA he)
    rwa [Subgroup.coe_inv, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv,
      mul_inv_cancel_left] at h

end K914.PairChart
