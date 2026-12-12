import Kourovka1489.JZRank
import Kourovka1489.JZSection

/-! # Bounds for the Frattini quotients in the order argument -/
namespace Kourovka1489.JZ
open Finset

variable {G : Type*} [Group G] [Finite G] {p m a s t : ℕ}

theorem frattini_rank (hp : p.Prime) (hm : Nat.card G = p^m)
    (hk : Nat.card (ConjClasses G) = Hall.count p m a)
    (ht : (6*a+8)*p^2 < p^s) (E : Subgroup G) [E.Normal]
    (hle : E ≤ gamma G (p^s-1)) (r : ℕ) (hr : r = 0 ∨ p=2 ∧ r=p^s)
    (hi : E.relIndex (gamma G (p^s-1)) ≤ p^r) :
    Nat.card (E ⧸ frattini E) ≤ p^(p^s) := by
  let : Fact p.Prime := ⟨hp⟩
  have hG := IsPGroup.of_card hm
  obtain ⟨k,hk'⟩ := ((hG.to_subgroup E).to_quotient (frattini E)).exists_card_eq
  by_contra! bad
  rw [hk',Nat.pow_lt_pow_iff_right hp.one_lt] at bad
  have hbig : p^(p^s+1) ≤ Nat.card (E ⧸ frattini E) := by
    rw [hk',Nat.pow_le_pow_iff_right hp.one_lt]
    exact bad
  obtain ⟨N,hn,hc,hu,hM⟩ := JZSection.exists_rank_quotient hp hG E r hle hi hbig
  apply Nat.not_lt.mpr (quotient_threshold hp hm hk N hc ?_ hM) ht
  rcases hr with h|⟨h,h'⟩
  · left; omega
  · exact Or.inr ⟨h,by omega⟩

theorem rank_gamma (hp : p.Prime) (hm : Nat.card G = p^m)
    (hk : Nat.card (ConjClasses G) = Hall.count p m a) (ht : (6*a+8)*p^2 < p^s) :
    let D := gamma G (p^s-1)
    Nat.card (D ⧸ frattini D) ≤ p^(p^s) := by
  exact frattini_rank hp hm hk ht _ le_rfl 0 (.inl rfl) (by rw [Subgroup.relIndex_self, pow_zero])

theorem rank_second (hp : p.Prime) (hm : Nat.card G = p^m)
    (hk : Nat.card (ConjClasses G) = Hall.count p m a) (ht : (6*a+8)*p^2 < p^s)
    (he : p = 2) :
    let D := gamma G (p^s-1)
    let E := (frattini D).map D.subtype
    Nat.card (E ⧸ frattini E) ≤ p^(p^s) := by
  intro D E
  apply frattini_rank hp hm hk ht E (Subgroup.map_subtype_le _) (p^s) (.inr ⟨he,rfl⟩)
  rw [JZSection.frattini_relIndex]
  exact rank_gamma hp hm hk ht

theorem index_gamma (hp : p.Prime) (hm : Nat.card G = p^m)
    (hk : Nat.card (ConjClasses G) = Hall.count p m a) (t : ℕ) :
    Nat.card G ≤ Nat.card (gamma G t) * p^(2*t+a) := by
  have hG := IsPGroup.of_card hm
  obtain ⟨f,hf⟩ := exists_profile G hp hG
  have he := profile_last G hp hm hf hk
  have hl : level G p t ≤ 2*t+a := by
    have hs := sum_width_aux G p t
    have hsum : ∑ i ∈ range t, (width G p i - 2) ≤ a := by
      have ha := profile_excess G hp hG hf (Group.nilpotencyClass G)
      rw [he] at ha
      rcases le_total t (Group.nilpotencyClass G) with h|h
      · exact (sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Nat.zero_le _)).trans ha
      · refine le_trans (le_of_eq ?_) ha
        symm
        apply sum_subset (range_mono h)
        intro i _ hi
        let : Fact p.Prime := ⟨hp⟩
        let : Group.IsNilpotent G := hG.isNilpotent
        have hci : Group.nilpotencyClass G ≤ i := Nat.le_of_not_gt (mt mem_range.mpr hi)
        have hb : gamma G i = ⊥ := Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hci
        simp [width, weight, hb]
    have hw : ∑ i ∈ range t, width G p i ≤ ∑ i ∈ range t, (2 + (width G p i - 2)) :=
      sum_le_sum (fun i _ => by omega)
    rw [sum_add_distrib, sum_const, smul_eq_mul, card_range] at hw
    unfold level
    omega
  have heq := (gamma G t).card_eq_card_quotient_mul_card_subgroup
  rw [heq, mul_comm]
  exact Nat.mul_le_mul_left _ ((prefix_card G hp hG t).le.trans
    (Nat.pow_le_pow_right hp.pos hl))

end Kourovka1489.JZ
