import K1829.SplitSeed

set_option autoImplicit false
namespace K1829
namespace Split
open Subgroup

variable {F : GClass} {G : Type} [Group G] [Finite G]
variable {I : ℕ → Prop}

theorem cut_one_side (h : Rules F) (seed : SeedRule F) (hi : Image F G)
    (hstable : Stable F I) (ih : Descent F I G)
    {M : Subgroup G} [M.Normal] (hp : M.index.Prime) (hpi : I M.index)
    (hm : Side (fun r => ¬ I r) (Nat.card M)) : Cut I G := by
  have : Fact M.index.Prime := ⟨hp⟩
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' M.index M.index_dvd_card
  let P := Subgroup.zpowers y
  have hP : Nat.card P = M.index := (Nat.card_zpowers y).trans hy
  have hps : Side I (Nat.card P) := by rw [hP]; exact side_prime hp hpi
  have hMP : M.IsComplement' P := Subgroup.isComplement'_of_coprime
    (by rw [hP]; exact M.card_mul_index) (hps.coprime hm).symm
  by_cases hme : M = ⊥
  · apply cut_of_commute hps hm hMP.sup_eq_top
    intro x hx _ _
    rw [(Subgroup.eq_bot_iff_forall M).mp hme x hx]
    exact Commute.one_left _
  by_cases hmin : ∀ N : Subgroup G, N.Normal → N ≤ M → N ≠ ⊥ → N = M
  · exact cut_of_minimal h hi hstable seed hp hpi hm hme hmin hP hMP
  push Not at hmin
  obtain ⟨N,hn,hle,hnb,hne⟩ := hmin
  exact cut_of_middle h hi ih hps hm hMP.sup_eq_top hnb (lt_of_le_of_ne hle hne)

theorem cut_left (h : Rules F) (seed : SeedRule F) (hi : Image F G)
    (hstable : Stable F I) (ih : Descent F I G)
    {M : Subgroup G} [M.Normal] (hp : M.index.Prime) (hpi : I M.index) : Cut I G := by
  have hne : M ≠ ⊤ := fun he => hp.ne_one (Subgroup.index_eq_one.mpr he)
  obtain ⟨A, B, ha, hb, he, sa, sb⟩ :=
    ih M (smaller hne) (image_normal h hi M)
  let L := A.map M.subtype
  let K := B.map M.subtype
  have hL : L.Normal := side_normal he sa sb
  have hK : K.Normal :=
    side_normal ((sup_comm _ _).trans he) sb (fun r hr hd hh => hh (sa r hr hd))
  have hLK : L ⊔ K = M := by
    unfold L K
    rw [← Subgroup.map_sup, he, Subgroup.map_top, M.subtype_range]
  have sK : Side (fun r => ¬ I r) (Nat.card K) := sb.map M.subtype
  by_cases hbot : L = ⊥
  · have hkm : K = M := by simpa [hbot] using hLK
    exact cut_one_side h seed hi hstable ih hp hpi (by rw [← hkm]; exact sK)
  exact cut_lift hLK hp hpi (sa.map M.subtype) sK
    (ih _ (smaller_quot hbot)
      (image_surj hi (QuotientGroup.mk' L) (QuotientGroup.mk'_surjective L)))

theorem cut_all (h : Rules F) (seed : SeedRule F) (hi : Image F G) (hs : Stable F I) :
    Cut I G := by
  classical
  suffices aux : ∀ n : ℕ, ∀ (H : Type) [Group H] [Finite H],
      Nat.card H = n → Image F H → ∀ J : ℕ → Prop, Stable F J → Cut J H by
    exact aux _ G rfl hi I hs
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H gH fH hn hH J hJ
    have hsol := image_solv h hH
    have step : ∀ K : ℕ → Prop, Stable F K → Descent F K H := by
      intro K hK X gX fX hlt hx
      exact ih _ (hlt.trans_eq hn) X rfl hx K hK
    cases subsingleton_or_nontrivial H with
    | inl hh =>
      have h1 : Nat.card H = 1 :=
        Nat.card_eq_one_iff_unique.mpr ⟨hh,inferInstance⟩
      exact ⟨⊤,⊥,inferInstance,inferInstance,sup_bot_eq _,
        by rw [Subgroup.card_top,h1]; exact side_one, by rw [Subgroup.card_bot]; exact side_one⟩
    | inr hnt =>
      obtain ⟨M,hM,hp⟩ := prime_index (G := H)
      by_cases hpi : J M.index
      · exact cut_left h seed hH hJ (step J hJ) hp hpi
      exact Cut.unflip (cut_left h seed hH hJ.flip (step _ hJ.flip) hp hpi)

theorem rel_symm {p q : ℕ} (h : Related F p q) : Related F q p := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

omit [Finite G] in
theorem spec_element (hi : Image F G) {x : G} {p : ℕ} (hp : p.Prime) (hne : x ≠ 1)
    (hs : IsPGroup p (Subgroup.zpowers x)) : Spec F p := by
  have : Fact p.Prime := ⟨hp⟩
  have hd := hs.card_eq_or_dvd.resolve_left (by
    rw [Nat.card_zpowers]
    exact mt orderOf_eq_one_iff.mp hne)
  exact image_spec hi hp (hd.trans (Subgroup.zpowers x).card_subgroup_dvd_card)

end Split

open Split in
theorem image_clean {F : GClass} (h : Rules F) (tr : TransRule F) (seed : SeedRule F)
    {G : Type} [Group G] [Finite G] (hG : Image F G) : Clean F G := by
  refine ⟨image_solv h hG, fun _ hp hd => image_spec hG hp hd, ?_⟩
  intro p q hp hq hnr x y hx hy
  by_cases hx1 : x = 1
  · rw [hx1]; exact Commute.one_left _
  have sp := spec_element hG hp hx1 hx
  let I := Related F p
  have hs : Stable F I := by
    intro r s sr ss hrs
    exact ⟨fun hr => tr sp sr ss hr hrs, fun hs => tr sp ss sr hs (rel_symm hrs)⟩
  have hc := cut_all h seed hG hs
  exact hc.comm (side_of_pgroup hp (show I p from Or.inl rfl) hx)
    (side_of_pgroup hq (show ¬ I q from hnr) hy)
    (Subgroup.mem_zpowers x) (Subgroup.mem_zpowers y)

end K1829

