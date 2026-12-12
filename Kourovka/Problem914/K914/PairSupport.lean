import K914.PairOps
import K914.RingTorsion

/-! Translating prime support between the derived group, matched factors and
conjugation operators. -/

set_option autoImplicit false
namespace K914.PairChart

open scoped commutatorElement
open PairOps

variable {G : Type*} [Group G] {A B : Subgroup G}
  {R : Type*} [NonUnitalCommRing R] (P : PairChart A B R)
  {π σ : Set ℕ} {u u' : A} {v v' : B} {x : R}

theorem comm_pi_iff (u : A) (v : B) :
    PiElem π ⁅(u:G), (v:G)⁆ ↔ AddPi π (P.comm u v) := by
  rw [← P.comm_val, addPi_iff]
  exact ⟨PiElem.of_map P.emb P.emb_inj, fun h => h.map P.emb⟩

theorem ker_left_supported (hk : PairKer π A B (u:G)) :
    Supported π (P.left u - 1) := by
  intro x
  have h := (P.comm_pi_iff u (P.b x)).mp (hk.2.2 _ (P.b x).property)
  rw [P.comm_lift_right] at h
  simpa only [neg_neg] using h.neg

theorem ker_left_vanish (hk : PairKer π A B (u:G)) (hd : Disjoint π σ)
    {x : R} (hx : AddPi σ x) : (P.left u - 1) x = 0 :=
  (P.ker_left_supported hk).vanish hd hx

theorem ker_left_eq_one (hfin : ∀ x : R, IsOfFinAddOrder x)
    (hk : PairKer π A B (u:G)) (he : ∀ x, AddPi π x → (P.left u - 1) x = 0) : u = 1 := by
  apply P.left_inj
  rw [map_one, ← sub_eq_zero]
  apply AddMonoid.End.ext
  intro x
  let a := primary π (Multiplicative.ofAdd x)
  let b := primary πᶜ (Multiplicative.ofAdd x)
  have hsplit : a.toAdd + b.toAdd = x := by
    exact congrArg Multiplicative.toAdd
      (primary_mul_compl π (show IsOfFinOrder (Multiplicative.ofAdd x) from hfin x))
  rw [← hsplit, map_add, he a.toAdd ((addPi_iff _ _).mpr (primary_piElem π (Multiplicative.ofAdd x))),
    P.ker_left_vanish hk disjoint_compl_right (x := b.toAdd) ((addPi_iff _ _).mpr (primary_piElem πᶜ (Multiplicative.ofAdd x))), add_zero]
  rfl

theorem disp_eq (h : (v:G) * u = (u':G) * v') :
    P.left (u⁻¹*u') - 1 = (1 - P.left u⁻¹) * (P.right v - 1) := by
  calc
    _ = P.left u⁻¹ * ((P.left u' - 1) - (P.left u - 1)) := by
      rw [sub_sub_sub_cancel_right, mul_sub, ← map_mul, ← map_mul, inv_mul_cancel, map_one]
    _ = _ := by
      rw [P.swap_left h, ← mul_sub_one, ← mul_assoc, mul_sub (P.left u⁻¹) (P.left u) 1, ← map_mul,
        inv_mul_cancel, map_one, mul_one]

theorem pi_a_injective : Function.Injective P.a := by
  intro x y h
  apply sub_eq_zero.mp
  apply P.ann
  intro z
  rw [sub_mul, sub_eq_zero]
  apply add_left_cancel (a := z)
  rw [← P.left_lift, ← P.left_lift, h]

theorem pi_b_injective : Function.Injective P.b := by
  intro x y h
  apply sub_eq_zero.mp
  apply P.ann
  intro z
  rw [sub_mul, sub_eq_zero]
  apply add_left_cancel (a := z)
  rw [← P.right_lift, ← P.right_lift, h]

theorem pi_left_torsion (hA : ∀ a ∈ A, IsOfFinOrder a) (x : R) :
    IsOfFinAddOrder x ∧ (∃ n : ℕ, 0 < n ∧ ∀ y : R, ((AddMonoid.End.mulLeft x) ^ n) y = 0) ∧
      ∀ q : ℕ, q.Prime → (q ∣ orderOf (P.a x : G) ↔ q ∣ addOrderOf x) :=
  adjoint_torsion (fun x => (P.a x : G))
    (fun _ _ e => P.pi_a_injective (Subtype.ext e))
    (fun x y => by rw [P.a_adj, Subgroup.coe_mul]) (fun x => hA _ (P.a x).property) x

theorem pi_left_iff (hA : ∀ a ∈ A, IsOfFinOrder a) (x : R) :
    PiElem π (P.a x : G) ↔ AddPi π x := by
  obtain ⟨hf, _, hs⟩ := P.pi_left_torsion hA x
  exact ⟨fun h => ⟨hf, fun q hq hd => h.2 q hq ((hs q hq).mpr hd)⟩,
    fun h => ⟨hA _ (P.a x).property, fun q hq hd => h.2 q hq ((hs q hq).mp hd)⟩⟩

theorem pi_right_iff (hB : ∀ b ∈ B, IsOfFinOrder b) (x : R) :
    PiElem π (P.b x : G) ↔ AddPi π x := by
  obtain ⟨hf, _, hs⟩ := adjoint_torsion (fun t => (P.b t : G))
    (fun _ _ e => P.pi_b_injective (Subtype.ext e))
    (fun x y => by rw [P.b_adj, Subgroup.coe_mul]) (fun t => hB _ (P.b t).property) x
  exact ⟨fun h => ⟨hf, fun q hq hd => h.2 q hq ((hs q hq).mpr hd)⟩,
    fun h => ⟨hB _ (P.b x).property, fun q hq hd => h.2 q hq ((hs q hq).mp hd)⟩⟩

theorem pi_left_pow (x : R) (n : ℕ) : ∃ y, P.a y = (P.a x)^n := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    rw [pow_zero]
    have h0 := P.a_adj 0 0
    rw [zero_add, zero_mul, add_zero] at h0
    exact mul_left_cancel (h0.symm.trans (mul_one (P.a 0)).symm)
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih
    exact ⟨y + x + y*x, by rw [P.a_adj, hy, pow_succ]⟩

theorem lift_ker (hA : ∀ a ∈ A, IsOfFinOrder a)
    {x : R} (hx : PiElem π (P.a x : G)) : PairKer π A B (P.a x : G) := by
  refine ⟨(P.a x).property, hx, ?_⟩
  intro b hb
  apply (P.comm_pi_iff (P.a x) ⟨b,hb⟩).mpr
  rw [P.comm_lift_left]
  exact (((P.pi_left_iff hA x).mp hx).map _).neg

include P in
theorem disp_primary_ker (hA : ∀ a ∈ A, IsOfFinOrder a) (π : Set ℕ)
    (h : (v:G) * u = (u':G) * v') :
    PairKer π A B (primary π ((u:G)⁻¹ * u')) := by
  obtain ⟨n, hn⟩ := primary_pow π ((u:G)⁻¹ * u')
  obtain ⟨y,hy⟩ := P.pi_left_pow (-(P.left u⁻¹ (P.comm u v))) n
  rw [(P.swap_lift h).1] at hy
  have hy' : (P.a y : G) = primary π ((u:G)⁻¹ * u') := by
    rw [hy, Subgroup.coe_pow, Subgroup.coe_mul, Subgroup.coe_inv, hn]
  rw [← hy']
  apply P.lift_ker hA
  rw [hy']
  exact primary_piElem _ _

theorem disp_primary_eq (hA : ∀ a ∈ A, IsOfFinOrder a)
    {d : A} (h : (v:G) * u = (u':G) * v') (hd : (d:G) = primary σ ((u:G)⁻¹ * u'))
    (hx : AddPi σ x) :
    (P.left d - 1) x = ((1 - P.left u⁻¹) * (P.right v - 1)) x := by
  have hmem := A.mul_mem (A.inv_mem u.property) u'.property
  let e : A := ⟨primary σᶜ ((u:G)⁻¹ * u'), primary_mem _ hmem⟩
  have he : PairKer σᶜ A B (e:G) := P.disp_primary_ker hA _ h
  have hde : u⁻¹*u' = d * e := by
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hd]
    exact (primary_mul_compl σ (hA _ hmem)).symm
  have hex : P.left e x = x :=
    sub_eq_zero.mp (P.ker_left_vanish (u := e) he disjoint_compl_left hx)
  rw [← P.disp_eq h, hde, map_mul]
  change P.left d x - x = P.left d (P.left e x) - x
  rw [hex]

end K914.PairChart

