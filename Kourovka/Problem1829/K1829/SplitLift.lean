import K1829.SplitBase

set_option autoImplicit false
namespace K1829.Split
open Subgroup

variable {F : GClass} {G : Type} [Group G]
variable {I : ℕ → Prop}

theorem card_pullback [Finite G] {L : Subgroup G} [L.Normal] (A : Subgroup (G ⧸ L)) :
    Nat.card (A.comap (QuotientGroup.mk' L)) = Nat.card A * Nat.card L := by
  let J := A.comap (QuotientGroup.mk' L)
  apply Nat.eq_of_mul_eq_mul_right J.index_pos
  calc
    Nat.card J * J.index = Nat.card G := J.card_mul_index
    _ = Nat.card (G ⧸ L) * Nat.card L := L.card_eq_card_quotient_mul_card_subgroup
    _ = Nat.card A * Nat.card L * J.index := by
      rw [← A.card_mul_index, show J.index = A.index from
        A.index_comap_of_surjective (QuotientGroup.mk'_surjective L)]
      ac_rfl

/-- Pull back the first factor modulo a normal subgroup of that side.
The new index divides the old prime index as well as the opposite side's order. -/
theorem cut_lift [Finite G] {M L K : Subgroup G} [L.Normal] [K.Normal]
    (hs : L ⊔ K = M) (hp : M.index.Prime) (hi : I M.index)
    (hl : Side I (Nat.card L)) (hk : Side (fun r => ¬ I r) (Nat.card K))
    (hq : Cut I (G ⧸ L)) : Cut I G := by
  obtain ⟨A, B, ha, hb, he, sa, sb⟩ := hq
  let f := QuotientGroup.mk' L
  let J := A.comap f
  have hJ : J.Normal := ha.comap f
  have hLJ : L ≤ J :=
    le_trans (QuotientGroup.ker_mk' L).ge (Subgroup.ker_le_comap f A)
  have hMJ : M ≤ J ⊔ K := by
    rw [← hs]
    exact sup_le_sup_right hLJ K
  have hind : (J ⊔ K).index ∣ Nat.card B := by
    refine (Subgroup.index_dvd_of_le (show J ≤ J ⊔ K from le_sup_left)).trans ?_
    rw [show J.index = A.index from A.index_comap_of_surjective (QuotientGroup.mk'_surjective L)]
    exact left_index he
  have htop : J ⊔ K = ⊤ := by
    apply Subgroup.index_eq_one.mp
    exact (((side_prime hp hi).dvd (Subgroup.index_dvd_of_le hMJ)).coprime sb).eq_one_of_dvd hind
  refine ⟨J, K, hJ, inferInstance, htop, ?_, hk⟩
  unfold J f
  rw [card_pullback]
  exact sa.mul hl

/-- Given normal subgroups on opposite sides, a splitting of the
smaller ambient group forces centralization between them. -/
theorem cut_comm_in {P N J : Subgroup G}
    (hp : Side I (Nat.card P)) (hn : Side (fun r => ¬ I r) (Nat.card N))
    (hpj : P ≤ J) (hnj : N ≤ J) (hc : Cut I J)
    {x y : G} (hx : x ∈ P) (hy : y ∈ N) : Commute x y := by
  have h1 : Side I (Nat.card (P.subgroupOf J)) := by
    rw [Nat.card_congr (subgroupOfEquivOfLe hpj).toEquiv]
    exact hp
  have h2 : Side (fun r => ¬ I r) (Nat.card (N.subgroupOf J)) := by
    rw [Nat.card_congr (subgroupOfEquivOfLe hnj).toEquiv]
    exact hn
  have hh := hc.comm h1 h2 (a := ⟨x,hpj hx⟩) (b := ⟨y,hnj hy⟩) hx hy
  exact congrArg J.subtype hh.eq

theorem commute_lift {M N P : Subgroup G} [N.Normal]
    (hp : Side I (Nat.card P)) (hm : Side (fun r => ¬ I r) (Nat.card M))
    (hnm : N ≤ M) (hs : Cut I (G ⧸ N))
    (hc : ∀ y ∈ P, ∀ u ∈ N, Commute y u)
    {x y : G} (hx : x ∈ M) (hy : y ∈ P) : Commute x y := by
  let f := QuotientGroup.mk' N
  have hq : Commute (f y) (f x) :=
    hs.comm (hp.map f) (hm.map f) (mem_map.mpr ⟨y,hy,rfl⟩) (mem_map.mpr ⟨x,hx,rfl⟩)
  let u := x * y * x⁻¹ * y⁻¹
  have hu : u ∈ N := by
    apply (QuotientGroup.eq_one_iff u).mp
    change f u = 1
    unfold u
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hq.symm.mul_inv_cancel, mul_inv_cancel]
  have hcy := (hc y hy u hu).symm
  have hup : u ^ orderOf y = 1 := by
    have hyu : u * y = MulAut.conj x y := by
      simp [u, MulAut.conj_apply, mul_assoc]
    have hpow : (u * y) ^ orderOf y = 1 := by
      rw [hyu, ← map_pow, pow_orderOf_eq_one, map_one]
    rwa [hcy.mul_pow, pow_orderOf_eq_one, mul_one] at hpow
  have h1 : u = 1 := by
    apply orderOf_eq_one_iff.mp
    exact ((hp.dvd ((orderOf_dvd_of_pow_eq_one hup).trans (P.orderOf_dvd_natCard hy))).coprime hm).eq_one_of_dvd
      (M.orderOf_dvd_natCard (hnm hu))
  change x * y * x⁻¹ * y⁻¹ = 1 at h1
  exact mul_inv_eq_one.mp (show x * y * (y * x)⁻¹ = 1 by rwa [mul_inv_rev, ← mul_assoc])

def Descent (F : GClass) (I : ℕ → Prop) (G : Type) : Prop :=
  ∀ (H : Type) [Group H] [Finite H], Nat.card H < Nat.card G → Image F H → Cut I H

theorem cut_of_commute {P M : Subgroup G} [M.Normal]
    (hp : Side I (Nat.card P)) (hm : Side (fun r => ¬ I r) (Nat.card M))
    (hs : M ⊔ P = ⊤) (hc : ∀ x ∈ M, ∀ y ∈ P, Commute x y) :
    Cut I G := by
  have hn : P.Normal := by
    apply Subgroup.normalizer_eq_top_iff.mp
    apply top_unique
    rw [← hs]
    refine sup_le (le_normalizer_iff.mpr ?_) le_normalizer
    intro x hx y hy
    rw [(hc x hx y hy).mul_inv_cancel]
    exact hy
  exact ⟨P, M, hn, inferInstance, (sup_comm _ _).trans hs, hp, hm⟩

theorem cut_of_middle [Finite G] (h : Rules F) (hi : Image F G) (ih : Descent F I G)
    {M N P : Subgroup G} [M.Normal] [N.Normal]
    (hp : Side I (Nat.card P)) (hm : Side (fun r => ¬ I r) (Nat.card M))
    (hs : M ⊔ P = ⊤) (hne : N ≠ ⊥) (hlt : N < M) : Cut I G := by
  let f := QuotientGroup.mk' N
  have hq := ih _ (smaller_quot hne) (image_surj hi f (QuotientGroup.mk'_surjective N))
  refine cut_of_commute hp hm hs fun x hx y hy =>
    commute_lift hp hm hlt.le hq ?_ hx hy
  obtain ⟨A,B,ha,hb,he,sa,sb⟩ := hq
  let J := A.comap f
  have hJ : J.Normal := ha.comap f
  have hPJ : P ≤ J := Subgroup.map_le_iff_le_comap.mp (side_le he (hp.map f) sb)
  have hNJ : N ≤ J := le_trans (QuotientGroup.ker_mk' N).ge (Subgroup.ker_le_comap f A)
  have hMB : M.map f ≤ B := side_le_right he (hm.map f) sa
  have hproper : J ≠ ⊤ := by
    intro hj
    apply hlt.not_ge
    intro m mM
    have hfA : f m ∈ A := show m ∈ J from hj.symm ▸ Subgroup.mem_top _
    have hfB : f m ∈ B := hMB (Subgroup.mem_map.mpr ⟨m,mM,rfl⟩)
    exact (QuotientGroup.eq_one_iff m).mp ((Subgroup.disjoint_def.mp (side_disjoint sa sb)) hfA hfB)
  have hc := ih _ (smaller hproper) (image_normal h hi J)
  exact fun _ hP _ hN =>
    cut_comm_in hp (hm.dvd (card_dvd_of_le hlt.le)) hPJ hNJ hc hP hN

end K1829.Split
