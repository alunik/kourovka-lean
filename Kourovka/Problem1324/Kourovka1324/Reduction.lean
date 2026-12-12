import Kourovka1324.Chain
import Kourovka1324.Normal
open Filter Topology Set Cardinal
namespace K1324
universe u
variable {G : Type u} [Group G] [TopologicalSpace G]

theorem central_subgroup (hc : Central G) (H : Subgroup G) : Central H := by
  intro t
  have ht : Tendsto ((↑) : H → G) (𝓝 (1 : H)) (𝓝 (1 : G)) :=
    continuous_subtype_val.tendsto (1 : H)
  filter_upwards [ht.eventually (hc t)] with x hx
  exact Subtype.ext hx

theorem common_support (hu : ℵ₀ < #G) {T : Set (Ultrafilter G)} (ht : T.Finite) :
    ∃ s : Set G, #s < #G ∧ ∀ p ∈ T, (∃ H : Subgroup G, #H < #G ∧ (H : Set G) ∈ p) → s ∈ p := by
  induction T, ht using Set.Finite.induction_on with
  | empty => exact ⟨∅,by simpa using (aleph0_pos.trans hu),by simp⟩
  | @insert p S _ _ ih =>
    obtain ⟨s,hs,ht⟩ := ih
    by_cases hp : ∃ H : Subgroup G, #H < #G ∧ (H : Set G) ∈ p
    · obtain ⟨H,hH,hp⟩ := hp
      refine ⟨(H : Set G) ∪ s, (mk_union_le _ _).trans_lt (add_lt_of_lt hu.le hH hs), ?_⟩
      rintro q (rfl|hq) he
      · exact mem_of_superset hp subset_union_left
      · exact mem_of_superset (ht q hq he) subset_union_right
    · refine ⟨s,hs,?_⟩
      rintro q (rfl|hq) he
      · exact False.elim (hp he)
      · exact ht q hq he

theorem small_model (hu : ℵ₀ < #G) (hf : Few G)
    (ih : ∀ K : Subgroup G, #K < #G → Goal K) :
    ∃ B : Subgroup G, (B : Set G).Countable ∧ LocalBase B := by
  obtain ⟨s,hs,hmem⟩ := common_support hu hf
  let K := Subgroup.closure s
  obtain ⟨C,ho,hc,-⟩ := ih K (closure_small hu hs)
  refine ⟨C.map K.subtype, ?_, ?_⟩
  · rw [Subgroup.coe_map]
    exact hc.image _
  intro H hH
  change {x : G | x ∈ H → x ∈ C.map K.subtype} ∈ 𝓝 (1 : G)
  apply eventually_of_all
  intro p hp
  by_cases hm : (H : Set G) ∈ p
  · have hk : (K : Set G) ∈ p :=
      mem_of_superset (hmem p hp ⟨H,hH,hm⟩) Subgroup.subset_closure
    have hr : Set.range ((↑) : K → G) ∈ p :=
      mem_of_superset hk fun x hx => ⟨⟨x,hx⟩,rfl⟩
    have hq : (p.comap Subtype.val_injective hr : Filter K) ≤ 𝓝 (1 : K) := by
      rw [Ultrafilter.coe_comap, Topology.IsInducing.subtypeVal.nhds_eq_comap]
      exact Filter.comap_mono hp
    have hC : (C : Set K) ∈ p.comap Subtype.val_injective hr :=
      hq (ho.mem_nhds C.one_mem)
    exact mem_of_superset ((Ultrafilter.mem_comap _ _ _).mp hC) fun x hx _ => hx
  · exact mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr hm)
      fun x hx hx' => False.elim (hx hx')

theorem pseudo_of_growth {I : Type u} [LinearOrder I] [OrderBot I] {B : Subgroup G}
    [T2Space G] (R : Ranks G I B) (hB : (B : Set G).Countable) (gr : Growth R) : Pseudo G := by
  classical
  obtain ⟨F,hF⟩ := gr
  obtain ⟨b,he⟩ := hB.exists_eq_range ⟨1,B.one_mem⟩
  let U : ℕ → Set G := fun i => {x | (x ∈ B ∨ i < F x) ∧ (x = b i → x = 1)}
  refine ⟨U, ?_, ?_⟩
  · intro n
    have h : ∀ᶠ x in 𝓝 (1 : G), x = b n → x = 1 := by
      by_cases hb : b n = 1
      · exact .of_forall fun x hx => hx.trans hb
      · filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
          (show (1 : G) ∈ ({b n} : Set G)ᶜ from Ne.symm hb)] with x hx hxb
        exact False.elim (hx hxb)
    filter_upwards [hF ⊥ n,h] with x hx hx'
    refine ⟨or_iff_not_imp_left.mpr fun hnb => ?_,hx'⟩
    simpa using (hx hnb).2 1 (le_of_eq ((R.base _).mpr B.one_mem))
  · intro x hx
    have hb : x ∈ B := (hx (F x)).1.resolve_right (lt_irrefl _)
    have hr : x ∈ range b := he ▸ (show x ∈ (B : Set G) from hb)
    obtain ⟨n,rfl⟩ := hr
    exact (hx n).2 rfl

theorem base_model (hf : Few G) (ih : ∀ K : Subgroup G, #K < #G → Goal K) :
    ∃ B : Subgroup G, (B : Set G).Countable ∧
      ∃ (I : Type u) (_ : LinearOrder I) (_ : OrderBot I) (_ : WellFoundedLT I),
        Nonempty (Ranks G I B) := by
  by_cases hu : ℵ₀ < #G
  · obtain ⟨B,hc,hl⟩ := small_model hu hf ih
    exact ⟨B,hc,rank_model hu hc hl⟩
  · haveI : Countable G := mk_le_aleph0_iff.mp (le_of_not_gt hu)
    refine ⟨⊤, Set.countable_univ.mono (Set.subset_univ _), ULift.{u} ℕ,
      inferInstance, inferInstance, inferInstance, ⟨⟨fun _ => ⊥, ?_, ?_, ?_, ?_⟩⟩⟩
    · simp
    · simp
    · simp
    · exact fun _ => .of_forall fun _ _ => Subgroup.mem_top _

end K1324
