import Kourovka859.Basic

open Set Filter Topology
open scoped commutatorElement
namespace Protasov

variable {Q : Type*} [Group Q]

/-- The last lower central term meeting C provides a point whose commutators
belong to the next term, which misses C. -/
private theorem local_step (F : Subgroup Q) (hn : Group.IsNilpotent F)
    {q : Q} (hq : q ∈ F) {C : Set Q} (hC : q ∈ C) (h1 : (1 : Q) ∉ C) :
    ∃ a ∈ C, ∃ J : Subgroup Q, (∀ z ∈ J, z ∉ C) ∧
      F ≤ Subgroup.normalizer (J : Set Q) ∧ ∀ g ∈ F, ⁅a,g⁆ ∈ J := by
  let p (n : ℕ) := ∀ z ∈ F.lowerCentralSeries n, z ∉ C
  have h0 : ¬p 0 := fun h => h q hq hC
  have he : ∃ n, p n := by
    obtain ⟨n, hn'⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries F).mp hn
    refine ⟨n, ?_⟩
    unfold p
    rw [hn']
    intro z hz
    rwa [Subgroup.mem_bot.mp hz]
  obtain ⟨n, hn₁, hn₂⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists h0 he
  unfold p at hn₁
  push Not at hn₁
  obtain ⟨a, ha, hac⟩ := hn₁
  exact ⟨a, hac, F.lowerCentralSeries (n + 1), hn₂,
    F.self_le_normalizer_lowerCentralSeries (n + 1),
    fun _ hg => Subgroup.commutator_mem_commutator ha hg⟩

variable [TopologicalSpace Q] [IsTopologicalGroup Q]

/-- Continuous words whose values at the chosen points eventually belong to J.
Evaluating at a cluster point gives a subgroup without choosing a convergent subnet. -/
private def wordLimits (a : Q) (u : Finset Q → Q) (J : Finset Q → Subgroup Q) :
    Subgroup Q where
  carrier := {z | ∃ f : Q → Q, Continuous f ∧ f a = z ∧
    ∀ᶠ s in atTop, f (u s) ∈ J s}
  one_mem' := ⟨fun _ => 1, continuous_const, rfl, Eventually.of_forall fun s => (J s).one_mem⟩
  mul_mem' := by
    rintro x y ⟨f,hf,rfl,h⟩ ⟨g,hg,rfl,h'⟩
    refine ⟨fun t => f t * g t, hf.mul hg, rfl, ?_⟩
    filter_upwards [h,h'] with s hs hs' using (J s).mul_mem hs hs'
  inv_mem' := by
    rintro x ⟨f,hf,rfl,h⟩
    refine ⟨fun t => (f t)⁻¹, hf.inv, rfl, ?_⟩
    filter_upwards [h] with s hs using (J s).inv_mem hs

theorem simple_comm [T2Space Q] [LocallyCompactSpace Q]
    (ln : LocalNil Q)
    (simpQ : ∀ H : Subgroup Q, H.Normal → IsClosed (H : Set Q) → H ≠ ⊤ → H = ⊥) :
    ∀ x y : Q, x * y = y * x := by
  classical
  intro q y
  by_contra hqy
  have hop : IsOpen {z : Q | z * y ≠ y * z} :=
    (isClosed_eq (continuous_id.mul (continuous_const (y := y)))
      (continuous_const.mul continuous_id)).isOpen_compl
  obtain ⟨C,hC,hq,hsub⟩ := exists_compact_subset hop (show q ∈ _ from hqy)
  have h1 : (1 : Q) ∉ C := fun hc => hsub hc (by simp)
  let F (s : Finset Q) := Subgroup.closure (insert q (s : Set Q))
  have hfg (s : Finset Q) : (F s).FG :=
    (Subgroup.fg_iff _).mpr ⟨_,rfl,s.finite_toSet.insert q⟩
  have hqF (s : Finset Q) : q ∈ F s := Subgroup.subset_closure (mem_insert _ _)
  have hgF (g : Q) : ∀ᶠ s in atTop, g ∈ F s := by
    filter_upwards [eventually_finset_mem_atTop g] with s hs
    exact Subgroup.subset_closure (mem_insert_of_mem _ hs)
  choose u hu J hmiss hnorm hcomm using fun s =>
    local_step (F s) (ln (F s) (hfg s)) (hqF s) (interior_subset hq) h1
  obtain ⟨a,ha,hcluster⟩ := hC.exists_mapClusterPt_of_frequently
    (l := atTop) (f := u) (Eventually.of_forall hu).frequently
  let H := wordLimits a u J
  have hnormal : H.Normal := by
    constructor
    rintro z ⟨f,hf,rfl,h⟩ g
    refine ⟨fun t => g * f t * g⁻¹, by fun_prop, rfl, ?_⟩
    filter_upwards [h, hgF g] with s hs hg
    exact (Subgroup.mem_normalizer_iff.mp (hnorm s hg) _).mp hs
  have hav : (H : Set Q) ⊆ (interior C)ᶜ := by
    rintro z ⟨f,hf,rfl,h⟩ hin
    have hfre : ∃ᶠ s in atTop, f (u s) ∈ interior C :=
      hcluster.frequently (hf.continuousAt (isOpen_interior.mem_nhds hin))
    obtain ⟨s,hs,hjs⟩ := (hfre.and_eventually h).exists
    exact hmiss s _ hjs (interior_subset hs)
  have hp : H.topologicalClosure ≠ ⊤ := by
    intro ht
    have hq' : q ∈ H.topologicalClosure := by rw [ht]; exact Subgroup.mem_top _
    exact closure_minimal hav isOpen_interior.isClosed_compl hq' hq
  have ht := simpQ _ (Subgroup.is_normal_topologicalClosure H)
    H.isClosed_topologicalClosure hp
  have hmem : ⁅a,y⁆ ∈ H := by
    refine ⟨fun t => ⁅t,y⁆, ?_, rfl, ?_⟩
    · simp only [commutatorElement_def]
      fun_prop
    · filter_upwards [hgF y] with s hs using hcomm s y hs
  have hmem' := H.le_topologicalClosure hmem
  rw [ht, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hmem'
  exact hsub ha hmem'

end Protasov
