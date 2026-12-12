import Kourovka1490.Gap
import Kourovka1489.LongPowerCore

/-!
# Nonvanishing of commutators in a bounded prefix

All indices are zero-based. The coclass controls the index of a lower
central term, while the length of the interval controls its order in the
quotient. Together these bounds exclude an abelian image.
-/
namespace Kourovka1490.Gap
open Kourovka1489
open scoped commutatorElement

universe u
variable {G : Type u} [Group G] [Finite G] {p m R a d n t b : ℕ}

private theorem level_rise (hp : p.Prime) (hg : IsPGroup p G)
    (hnt : n ≤ t) (ht : t ≤ Group.nilpotencyClass G) :
    level G p n + t ≤ level G p t + n := by
  induction t, hnt using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih =>
    have h := ih (by omega)
    have hw := width_pos G hp hg (i := t) (by omega)
    rw [level_succ]
    omega

/-- A tail starting at n cannot commute with itself throughout this prefix. -/
theorem commutator_nonzero (hp : p.Prime) (hlarge : 2*3^R+1+a+1 < p)
    (hm : Nat.card G = p^m) (hR : m ≤ Group.nilpotencyClass G + R)
    (hd : d < Group.nilpotencyClass G)
    (hk : Nat.card (ConjClasses («prefix» G (d+1))) ≤ (2*3^R+1+a+1)*p^3)
    (hn : 2*n+R+6 ≤ d) :
    ¬ ⁅gamma G n, gamma G n⁆ ≤ gamma G (2*n+R+6) := by
  intro hcomm
  let t := 2*n+R+6
  have hg : IsPGroup p G := IsPGroup.of_card hm
  have hnt : n ≤ t := by unfold t; omega
  have htd : t ≤ d := hn
  have hkt : Nat.card (ConjClasses («prefix» G t)) < p^4 := by
    have hle := prefix_classes_mono G hp hg (htd.trans (Nat.le_succ d))
    rw [pow_succ' p 3]
    exact (hle.trans hk).trans_lt (Nat.mul_lt_mul_of_pos_right hlarge (pow_pos hp.pos _))
  have hcard := RunCount.prefix_gamma_card G hp hg hnt
  have hidx : Nat.card («prefix» G t) ≤ Nat.card (gamma («prefix» G t) n) * p ^ level G p n := by
    rw [prefix_card G hp hg, hcard, ← pow_add, Nat.sub_add_cancel (level_mono G p hnt)]
  obtain ⟨x,hx,hcx⟩ := Power.exists_small hp (hg.to_quotient (gamma G t)) hkt
    (gamma («prefix» G t) n) (level G p n) hidx
  have hab : ⁅gamma («prefix» G t) n, gamma («prefix» G t) n⁆ = ⊥ :=
    Count.prefix_commute G hcomm
  have hle : gamma («prefix» G t) n ≤ Subgroup.centralizer ({x} : Set («prefix» G t)) :=
    (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hab).trans
      (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr hx))
  have hu := (Subgroup.card_le_of_le hle).trans hcx
  rw [hcard, Nat.pow_le_pow_iff_right hp.one_lt] at hu
  have h0 : weight G p 0 = m := by
    simp only [weight, gamma, Subgroup.lowerCentralSeries_zero, Subgroup.card_top, hm,
      Nat.log_pow hp.one_lt]
  have hc : level G p (Group.nilpotencyClass G) ≤ m := by
    unfold level
    rw [h0]
    exact Nat.sub_le _ _
  have hnt' := level_rise hp hg hnt (htd.trans hd.le)
  have hnc := level_rise hp hg (hnt.trans (htd.trans hd.le)) le_rfl
  have ht : t = 2*n+R+6 := rfl
  omega

/-- A normal subgroup escaping an exact center contains the entire term
when the corresponding factor has order p. -/
theorem gamma_le_of_exact_center (hp : p.Prime) (hg : IsPGroup p G)
    (hw : width G p b = 1) (he : ExactCenter G b)
    (H : Subgroup G) [H.Normal] {z : G} (hz : z ∉ gamma G b) (hmem : z ∈ H) :
    gamma G b ≤ H := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := hg.isNilpotent
  have step (i : ℕ) (hi : i ≤ b) :
      ∃ u : G, u ∈ H ∧ u ∈ gamma G i ∧ u ∉ gamma G (b+1) := by
    induction i with
    | zero =>
      exact ⟨z,hmem,Subgroup.mem_top _,fun h => hz (LongPower.gamma_anti G (Nat.le_succ b) h)⟩
    | succ i ih =>
      obtain ⟨u,hu,hiu,hnu⟩ := ih (by omega)
      by_cases hb : u ∈ gamma G b
      · exact ⟨u,hu,LongPower.gamma_anti G hi hb,hnu⟩
      have hn : ¬ ∀ y : G, ⁅u,y⁆ ∈ gamma G (b+1) := fun h => hb (he u h)
      obtain ⟨y,hy⟩ := not_forall.mp hn
      exact ⟨⁅u,y⁆,Subgroup.commutator_le_left H ⊤
        (Subgroup.commutator_mem_commutator hu (Subgroup.mem_top y)),
        Subgroup.commutator_mem_commutator hiu (Subgroup.mem_top y),hy⟩
  obtain ⟨u,hu,hbu,hnu⟩ := step b le_rfl
  apply JZSection.le_of_le_sup_commutator
  exact LongPower.le_of_singleton hp hg hw _ le_sup_right hbu hnu
    ((le_sup_left : H ≤ H ⊔ gamma G (b+1)) hu)

/-- An element outside the exact center acts nontrivially on the tail
before the bounded cutoff. -/
theorem action_nonzero (hp : p.Prime) (hlarge : 2*3^R+1+a+1 < p)
    (hm : Nat.card G = p^m) (hR : m ≤ Group.nilpotencyClass G + R)
    (hd : d < Group.nilpotencyClass G)
    (hk : Nat.card (ConjClasses («prefix» G (d+1))) ≤ (2*3^R+1+a+1)*p^3)
    (hbd : 2*b+R+10 ≤ d) (hw : width G p b = 1) (he : ExactCenter G b)
    {z : G} (hz : z ∉ gamma G b) :
    ¬ (∀ y ∈ gamma G b, ⁅y,z⁆ ∈ gamma G (2*b+R+6)) := by
  intro hcomm
  apply commutator_nonzero hp hlarge hm hR hd hk (n := b) (by omega)
  let N := gamma G (2*b+R+6)
  let H := (Subgroup.centralizer (gamma (G ⧸ N) b : Set (G ⧸ N))).comap
    (QuotientGroup.mk' N)
  have hzH : z ∈ H := by
    unfold H
    rw [Subgroup.mem_comap, ← JZSection.quotient_gamma,
      Subgroup.mem_centralizer_iff_commutator_eq_one]
    rintro _ ⟨y,hy,rfl⟩
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (hcomm y hy)
  change ⁅gamma G b, gamma G b⁆ ≤ N
  rw [← QuotientGroup.ker_mk' N, ← Subgroup.map_eq_bot_iff, Subgroup.map_commutator,
    Subgroup.commutator_eq_bot_iff_le_centralizer, Subgroup.map_le_iff_le_comap,
    JZSection.quotient_gamma]
  exact gamma_le_of_exact_center hp (IsPGroup.of_card hm) hw he H hz hzH

end Kourovka1490.Gap
