import Roman.Layer
import Roman.Test
import Roman.Capture
import Roman.Closure
import Roman.Rec

/-! Rational separation forces every cyclic shift submodule in the
abelian layer to be finitely generated. -/
namespace Roman
open Subgroup

variable {G : Type*} [Group G]

private lemma commute_down {N : Subgroup G} [N.Normal] (hn : Noeth N)
    (a t : G) (h : Commute (QuotientGroup.mk' N t) (QuotientGroup.mk' N a)) :
    Commute (QuotientGroup.mk' (radical G) t) (QuotientGroup.mk' (radical G) a) :=
  commute_mod.mpr (hn.le_radical (commute_mod.mp h))

lemma commute_pow_down {N : Subgroup G} [N.Normal] (hn : Noeth N)
    (a t : G) (n : ℕ) (h : Commute ((QuotientGroup.mk' N t)^n) (QuotientGroup.mk' N a)) :
    Commute ((QuotientGroup.mk' (radical G) t)^n) (QuotientGroup.mk' (radical G) a) := by
  rw [← map_pow] at h ⊢
  exact commute_down hn a _ h

variable [Group.IsSolvable G]
variable (ic : IC G) (o : OrbitLaw G)
variable (oq : ∀ N : Subgroup G, ∀ [N.Normal], Noeth N → OrbitLaw (G ⧸ N))
variable (A : Subgroup (G ⧸ radical G)) [A.Normal] [IsMulCommutative A]

include ic o oq in
lemma shift_recurrence (a t : G) (ha : QuotientGroup.mk' (radical G) a ∈ A) :
    let q := QuotientGroup.mk' (radical G)
    q a ∈ Subgroup.closure {x | ∃ n : ℕ, 0 < n ∧ (q t)^n * q a * ((q t)^n)⁻¹ = x} := by
  intro q
  by_contra h
  obtain ⟨M,hM,he⟩ := test_map_marker q A a t ha h
  let u := t^(2*M)
  let b := t^M*a*(t^M)⁻¹
  let S := Subgroup.closure (test u a b)
  have loc : Noeth S := local_noeth A S (rat_test ic u a b).fg ((closure_le _).mpr he)
  obtain ⟨N,norm,hn,hN⟩ :=
    cover_subgroup (loc (S ⊓ radical G) inf_le_left) inf_le_right
  let f := QuotientGroup.mk' N
  have shift (i : ℤ) : q (u^i*a*(u^i)⁻¹) ∈ A := by
    rw [map_mul, map_mul, map_inv]
    exact Subgroup.Normal.conj_mem _ ha _
  have hc (i j : ℤ) : Commute ((f u)^i*f a*((f u)^i)⁻¹) ((f u)^j*f a*((f u)^j)⁻¹) := by
    have hx := comm_in_layer A (shift i) (shift j)
    obtain ⟨P,pn,hp,hx'⟩ := hx
    obtain ⟨g,hg⟩ := capture o P hp u a b i j hx'
    have inS := (show S ⊓ radical G ≤ N from hN)
      ⟨Subgroup.subset_closure hg, hp.le_radical (pn.conj_mem _ hx' g)⟩
    have inN := norm.conj_mem _ inS g⁻¹
    have hm : Commute (f (u^i*a*(u^i)⁻¹)) (f (u^j*a*(u^j)⁻¹)) := by
      apply commute_mod.mpr
      simpa only [inv_mul_cancel_left,inv_inv,mul_inv_cancel_right,mul_assoc,inv_mul_cancel,
        one_mul,mul_one] using inN
    simpa only [map_mul,map_inv,map_zpow] using hm
  obtain ⟨k,hk,hem⟩ := oq N hn (f a) (f u) hc
  have final := commute_pow_down hn a u k hem
  apply h
  apply Subgroup.subset_closure
  refine ⟨2*M*k, by positivity, ?_⟩
  have e : q u = q t ^ (2*M) := map_pow _ _ _
  rw [pow_mul, ← e]
  exact final.mul_inv_cancel

include ic o oq in
lemma shifts_fg (a t : G) (ha : QuotientGroup.mk' (radical G) a ∈ A) :
    let q := QuotientGroup.mk' (radical G)
    (Subgroup.closure (Set.range fun i : ℤ => q t ^ i * q a * (q t ^ i)⁻¹)).FG := by
  intro q
  apply orbit_fg
  · exact shift_recurrence ic o oq A a t ha
  · rw [← map_inv]
    exact shift_recurrence ic o oq A a t⁻¹ ha

end Roman
