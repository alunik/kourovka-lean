import Kourovka1490.TailPowerMap
import Kourovka1489.RunCount

/-!
# The p-th power relation in the original group

Conjugation by the inverse gives the leading right bracket. The error
advances one extra step, so it disappears at the last layer.
-/

namespace Kourovka1490.TailPower

open Kourovka1489 Kourovka1489.LongPower Subgroup
open scoped commutatorElement

universe u v

variable {G : Type u} [Group G] {a p i r : ℕ}

theorem bracket_error (x y : G) {w : G} (hw : w ∈ gamma G i) :
    ∃ e ∈ gamma G (i+1), ⁅y*w,x⁆ = ⁅y,x⁆ * e := by
  let t := ⁅y,x⁆⁻¹ * y
  have hc : ⁅w,x⁆ ∈ gamma G (i+1) := Subgroup.commutator_mem_commutator hw (mem_top x)
  have hn : (gamma G (i+1)).Normal := inferInstance
  refine ⟨_, hn.conj_mem _ hc t, ?_⟩
  rw [commutatorElement_mul_left_eq_conj_mul]
  unfold t
  group

variable (P : ClassTwo (gamma G a))

theorem difference_error (x : G) (v : Linear P) (hv : v ∈ level P i) :
    ∃ e ∈ gamma G (i+2),
      ((difference (gamma G a) P x⁻¹ v).val : G) = ⁅(v.val : G),x⁆ * e := by
  let y : G := v.val
  let c := ⁅y,x⁆
  let d := ⁅c⁻¹,x⁻¹⁆
  have hc : c ∈ gamma G (i+1) := Subgroup.commutator_mem_commutator
    (show y ∈ gamma G i from hv) (mem_top x)
  have hd : d ∈ gamma G (i+2) := Subgroup.commutator_mem_commutator
    ((gamma G (i+1)).inv_mem hc) (mem_top _)
  have he : ⁅x⁻¹,y⁆ = c*d := by
    simp only [c, d, commutatorElement_def]
    group
  have hq : ⁅⁅x⁻¹,y⁆,y⁻¹⁆ ∈ gamma G (i+2) :=
    Subgroup.commutator_mem_commutator (comm_mem_next x⁻¹ (show y ∈ gamma G i from hv))
      (mem_top _)
  refine ⟨_,(gamma G (i+2)).mul_mem hd ((gamma G (i+2)).pow_mem hq P.k), ?_⟩
  rw [difference_val]
  change ⁅x⁻¹,y⁆ * _ = c * (d * _)
  rw [← mul_assoc, ← he]

theorem iterate_error (x : G) (v : Linear P) (n : ℕ) :
    ∃ e ∈ gamma G (a+n+1),
      (((difference (gamma G a) P x⁻¹ ^ n) v).val : G) = chain x v.val n * e := by
  induction n with
  | zero =>
    refine ⟨1, one_mem _, ?_⟩
    rw [pow_zero, mul_one]
    rfl
  | succ n ih =>
    obtain ⟨w,hw,he⟩ := ih
    have hl := raise_pow P x⁻¹ v (i := a) v.val.property n
    obtain ⟨e,he',h⟩ := difference_error P x _ hl
    obtain ⟨z,hz,hz'⟩ := bracket_error x (chain x v.val n) hw
    refine ⟨z*e,(gamma G (a+n+2)).mul_mem hz he', ?_⟩
    rw [pow_succ']
    change ((difference (gamma G a) P x⁻¹ ((difference (gamma G a) P x⁻¹ ^ n) v)).val : G)
      = ⁅chain x v.val n,x⁆ * (z*e)
    rw [h, he, hz', mul_assoc]

include P in
theorem chain_formula (hp : p.Prime) (ht : gamma G (a+p+1) = ⊥)
    (M : PowerMap G p a) {x y : G} (hx : x^p ∈ Subgroup.center G) (hy : y ∈ gamma G a) :
    chain x y p = (⁅y,x⁆ ^ p)⁻¹ := by
  let v : Linear P := ⟨⟨y,hy⟩⟩
  have hi : (x⁻¹)^p ∈ Subgroup.center G := by
    rw [inv_pow]
    exact (Subgroup.center G).inv_mem hx
  have hd := difference_identity P hp ht hi v
  obtain ⟨w,hw,h⟩ := iterate_error P x v p
  rw [ht, Subgroup.mem_bot] at hw
  rw [hw,mul_one] at h
  obtain ⟨e,he,he'⟩ := difference_error P x v (i:=a) hy
  have eq := congrArg (fun z : Linear P => (z.val : G)) hd
  change (((difference (gamma G a) P x⁻¹ ^ p) v).val : G) =
    (((p • difference (gamma G a) P x⁻¹ v).val : G))⁻¹ at eq
  rw [h, Linear.val_nsmul, Subgroup.coe_pow, he',
    M.same (Subgroup.commutator_mem_commutator hy (mem_top x)) he] at eq
  exact eq

def PowerMap.hom (M : PowerMap G p a) : gamma G (a+1) →* G where
  toFun u := ((u.val : G)^p)⁻¹
  map_one' := by simp
  map_mul' := by
    intro u v
    change ((u.val * v.val)^p)⁻¹ = (u.val^p)⁻¹ * (v.val^p)⁻¹
    rw [M.mul _ u.property _ v.property,
      Subgroup.mem_center_iff.mp (M.cent _ v.property) (u.val^p), mul_inv_rev]

theorem three [Finite G] (hp : p.Prime) (hg : IsPGroup p G) (ho : 2 < p)
    (ht : gamma G (a+p+1) = ⊥) (hc : a+p+1 ≤ a+a+1+a+1)
    (hgen : Subgroup.closure {g : G | g^p ∈ Subgroup.center G} = ⊤)
    {x y z u v w : G}
    (hx : x^p ∈ Subgroup.center G) (hy : y^p ∈ Subgroup.center G)
    (hz : z^p ∈ Subgroup.center G)
    (hu : u ∈ gamma G a) (hv : v ∈ gamma G a) (hw : w ∈ gamma G a)
    (i j k : ℕ) (h : ⁅u,x⁆^i * ⁅v,y⁆^j * ⁅w,z⁆^k ∈ gamma G (a+2)) :
    chain x u p ^ i * chain y v p ^ j * chain z w p ^ k = 1 := by
  obtain ⟨P⟩ := classTwo_exists hp hg ho (a:=a) (le_bot_iff.mp ((gamma_anti G hc).trans_eq ht))
  have M := power_map P hp ho ht hc hgen
  let U : gamma G (a+1) := ⟨⁅u,x⁆,Subgroup.commutator_mem_commutator hu (mem_top x)⟩
  let V : gamma G (a+1) := ⟨⁅v,y⁆,Subgroup.commutator_mem_commutator hv (mem_top y)⟩
  let W : gamma G (a+1) := ⟨⁅w,z⁆,Subgroup.commutator_mem_commutator hw (mem_top z)⟩
  have H : M.hom (U^i * V^j * W^k) = 1 := by
    change ((⁅u,x⁆^i * ⁅v,y⁆^j * ⁅w,z⁆^k)^p)⁻¹ = 1
    rw [M.next _ h, inv_one]
  rw [map_mul, map_mul, map_pow, map_pow, map_pow] at H
  rw [chain_formula P hp ht M hx hu, chain_formula P hp ht M hy hv,
    chain_formula P hp ht M hz hw]
  exact H

theorem map_chain {H : Type v} [Group H] (f : G →* H) (x y : G) (n : ℕ) :
    f (chain x y n) = chain (f x) (f y) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chain, map_commutatorElement, ih, chain]

/-- Transport a three-factor relation between first brackets to the final
layer in G, applying the class-two calculation only in the prefix quotient. -/
theorem three_prefix [Finite G] (hp : p.Prime) (hg : IsPGroup p G) (ho : 2 < p)
    (hr : a+p+1 = r) (ht : r ≤ a+a+1+a+1)
    (hgen : Subgroup.closure {g : «prefix» G r | g^p ∈ Subgroup.center («prefix» G r)} = ⊤)
    {x y z u v w : G}
    (hx : (QuotientGroup.mk' (gamma G r) x)^p ∈ Subgroup.center («prefix» G r))
    (hy : (QuotientGroup.mk' (gamma G r) y)^p ∈ Subgroup.center («prefix» G r))
    (hz : (QuotientGroup.mk' (gamma G r) z)^p ∈ Subgroup.center («prefix» G r))
    (hu : u ∈ gamma G a) (hv : v ∈ gamma G a) (hw : w ∈ gamma G a)
    (i j k : ℕ) (h : ⁅u,x⁆^i * ⁅v,y⁆^j * ⁅w,z⁆^k ∈ gamma G (a+2)) :
    chain x u p ^ i * chain y v p ^ j * chain z w p ^ k ∈ gamma G r := by
  let f := QuotientGroup.mk' (gamma G r)
  have hm {n : ℕ} {t : G} (h : t ∈ gamma G n) : f t ∈ gamma («prefix» G r) n := by
    unfold «prefix»
    rw [← JZSection.quotient_gamma]
    exact ⟨t,h,rfl⟩
  have h' := hm h
  simp only [map_mul, map_pow, map_commutatorElement] at h'
  have hb : gamma («prefix» G r) (a+p+1) = ⊥ := by
    rw [hr]
    exact RunCount.prefix_gamma_bot G r
  have eq := three hp (hg.to_quotient (gamma G r)) ho hb (hr.le.trans ht) hgen hx hy hz
    (hm hu) (hm hv) (hm hw) i j k h'
  apply (QuotientGroup.eq_one_iff (N := gamma G r) _).mp
  change f (chain x u p ^ i * chain y v p ^ j * chain z w p ^ k) = 1
  simp only [map_mul, map_pow, map_chain]
  exact eq

#print axioms three_prefix

end Kourovka1490.TailPower
