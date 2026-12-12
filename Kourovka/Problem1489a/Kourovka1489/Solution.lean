import Kourovka1489.TrackedCriterion
import Kourovka1489.Sorted
import Kourovka1489.Progression
import Kourovka1489.WeightsGraded
import Kourovka1489.Three

/-! # Kourovka 14.89(a)

All group indices count from zero. The two final branches are separated at
gap three. A sufficiently long progression has gap at most p/2, which gives
the characteristic restriction required in the larger-gap calculation.
-/
namespace Kourovka1489
open Finset
universe u

variable (G : Type u) [Group G] [Finite G] {p a b N C : ℕ} {f : ℕ → ℕ}

theorem short_class (hp : p.Prime) (hG : IsPGroup p G) (hf : Profile G p f)
    (hend : f (Group.nilpotencyClass G) = a)
    (hpoly : 25*(6*a+8)^2 < p) : Group.nilpotencyClass G < p^7 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨m,hm⟩ := hG.exists_card_eq
  obtain ⟨b,hb⟩ := hall_law p hp G m hm
  have he := profile_last G hp hm hf hb
  rw [← he,hend] at hb
  have ho := order_bound hp hm hb
  have hu := Nat.mul_lt_mul_of_pos_right hpoly (pow_pos hp.pos 6)
  have hh := coclass_sum G hp hm
  rw [pow_succ' p 6]
  omega

theorem short_count (hp : p.Prime) (hG : IsPGroup p G) (hf : Profile G p f)
    (hend : f (Group.nilpotencyClass G) = a) (hw : (wide G p).card ≤ N)
    (hk : Nat.card (ConjClasses G) ≤ C*p^3) (hC : C < p)
    (hpair : 2*Pair.budget N C+2 < p)
    (hchar : 14*a+33 < p) (hpoly : 25*(6*a+8)^2 < p) (hwt : (a+4)^2 < p) :
    (doublesAt G p f b).card ≤ 6*a+22 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := hG.isNilpotent
  have ho : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  have hsmall : Nat.card (ConjClasses G) < p^4 :=
    hk.trans_lt (by rw [pow_succ' p 3]; exact Nat.mul_lt_mul_of_pos_right hC (pow_pos hp.pos _))
  have hc := short_class G hp hG hf hend hpoly
  let R := 6*a+20
  by_contra! hbad
  obtain ⟨e,hs,hn⟩ := sorted_doubles G (p:=p) (b:=b) (f:=f) (R:=R+1) hbad
  have hdeg (k : ℕ) (h : k ≤ R+1) : e k < Group.nilpotencyClass G :=
    mem_range.mp (mem_filter.mp (mem_filter.mp (hs k h).2).1).1
  have hpos := hdeg 0 (by omega)
  obtain ⟨hfirst,hrest⟩ := initial_widths G hp hG le_rfl (by omega) ((prefix_class_le G _).trans_lt hsmall)
  have hall (k : ℕ) (hk : 1 ≤ k) : width G p k ≤ 2 := by
    by_cases ht : k < Group.nilpotencyClass G
    · exact hrest k hk ht
    · have hb : gamma G k = ⊥ :=
        Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr (by omega)
      simp [width,weight,hb]
  have hsep (k : ℕ) (hk' : k < R) (hgap : e k+1 < e (k+1)) :
      width G p 0 = 2 ∧ FirstWide G p (e (k+1)-e k-1) := by
    obtain ⟨h0,hd,hd'⟩ := sep_gap G hp hG ho hf (hs k (by omega)).1 hgap
      (hs k (by omega)).2 (hs (k+1) (by omega)).2 (hn k (by omega)).2
      hc hw hk hpair hfirst hrest
    exact ⟨h0,by omega,hd,hd'⟩
  obtain ⟨D,h0,h3,hodd,hD,hmin,hb,ht⟩ :=
    progression G hp hG hf hs hn hsep (a:=a) le_rfl hend hchar hsmall
  by_cases h : D = 3
  · subst D
    have hlen := hdeg (4*a+3) (by unfold R; omega)
    have hm := hb (4*a+3) (by unfold R; omega)
    have hh := mem_range.mp (mem_filter.mp (mem_filter.mp hm).1).1
    apply no_odd_block G hp hG hf hend.le h0 (by omega)
    exact Three.odd_widths G hp hG hf (by omega) h0 (hall 3 (by decide)) (hall 4 (by decide))
      (m:=2*a+1) (i:=e 0) (b:=b)
      (fun k hk' => hb k (by unfold R; omega))
      (fun k hk' q hq => ht k (by unfold R; omega) q hq)
  · have h5 : 5 ≤ D := by obtain ⟨n,hn'⟩ := hodd; omega
    exact Weights.no_repeated_group G hp hG hf hend h5 hD hwt h0 hmin.2.2 (fun k hk _ => hall k hk)
      (i:=e 0) (b:=b) (fun k h => hb k (by unfold R; omega))
      (fun k h => ht k (by unfold R; omega))

theorem short_doubles : ShortDoubles.{u} := by
  intro a
  refine ⟨6*a+22,?_⟩
  intro N C
  refine ⟨C+2*Pair.budget N C+3+(14*a+33)+25*(6*a+8)^2+(a+4)^2,?_⟩
  intro p hp hlo G _ _ hG hw hk f hf ha b _
  let z := f (Group.nilpotencyClass G)
  have h1 := Nat.pow_le_pow_left (show 6*z+8 ≤ 6*a+8 by unfold z; omega) 2
  have h2 := Nat.pow_le_pow_left (show z+4 ≤ a+4 by unfold z; omega) 2
  have hz : z ≤ a := ha
  exact (short_count G hp hG hf (a:=z) (b:=b) rfl hw hk
    (by omega) (by omega) (by omega) (by omega) (by omega)).trans (by omega)

/-- The uniform coclass bound in part (a). -/
theorem uniform_coclass : UniformCoclass.{u} := uniform_of_short short_doubles

set_option autoImplicit false in
/-- For each abundance there is one coclass bound for all primes. -/
theorem kourovka_14_89a : ∀ a : ℕ, ∃ r : ℕ, ∀ (p n e : ℕ), p.Prime → e ≤ 1 →
    ∀ (G : Type u) [Group G] [Finite G], Nat.card G = p ^ (2*n + e) →
      Nat.card (ConjClasses G) = n * (p ^ 2 - 1) + p ^ e + a * (p ^ 2 - 1) * (p - 1) →
        2*n + e ≤ Group.nilpotencyClass G + r := uniform_coclass

end Kourovka1489
