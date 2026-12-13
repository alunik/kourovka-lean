import K862.Defs
import K862.Escape

/-! Necessity of the minimum and finite avoidance conditions. -/

set_option autoImplicit false
open Set Filter
open scoped Topology
universe u
namespace K862
namespace Necessity

variable {G : Type u} [Group G] [TopologicalSpace G]

private theorem cn_eq {K L : CN G} (h : K.grp = L.grp) : K = L := by
  cases K
  cases L
  cases h
  rfl

private theorem openHit {U : Set G} (hu : IsOpen U) : IsOpen (hit U) :=
  TopologicalSpace.GenerateOpen.basic _ ⟨U, hu, Or.inl rfl⟩

private theorem openInside {U : Set G} (hu : IsOpen U) : IsOpen (inside U) :=
  TopologicalSpace.GenerateOpen.basic _ ⟨U, hu, Or.inr rfl⟩

private theorem cluster (hc : IsCompact (Set.univ : Set (CN G))) (K : ℕ → CN G) :
    ∃ L : CN G, MapClusterPt L atTop K := by
  obtain ⟨L, _, h⟩ := hc.exists_mapClusterPt_of_frequently
    (l := (atTop : Filter ℕ)) (f := K)
    (Eventually.of_forall (fun i => mem_univ (K i))).frequently
  exact ⟨L, h⟩

private theorem cluster_misses {K : ℕ → CN G} {L : CN G}
    (h : MapClusterPt L atTop K) {U : Set G} (hu : IsOpen U)
    (hm : ∀ᶠ i in atTop, K i ∉ hit U) : L ∉ hit U := by
  intro hL
  exact (mapClusterPt_iff_frequently.1 h _ ((openHit hu).mem_nhds hL)) hm

/-- A maximal normal subgroup missing an open set is automatically closed. -/
private def maximalMiss (U : Set G) (K : CN G) : Prop :=
  K ∉ hit U ∧ ∀ L : CN G, L ∉ hit U → K.grp ≤ L.grp → L.grp ≤ K.grp

variable [IsTopologicalGroup G]

private theorem enlarge {U : Set G} (hu : IsOpen U) (H : Subgroup G)
    (hn : H.Normal) (hm : (H : Set G) ⊆ Uᶜ) :
    ∃ K : CN G, H ≤ K.grp ∧ maximalMiss U K := by
  let S : Set (Subgroup G) := {L | L.Normal ∧ (L : Set G) ⊆ Uᶜ}
  have chain (c : Set (Subgroup G)) (hs : c ⊆ S) (hc : IsChain (· ≤ ·) c)
      (Q : Subgroup G) (hq : Q ∈ c) :
      ∃ M ∈ S, ∀ Z ∈ c, Z ≤ M := by
    have hmem (n : G) : n ∈ sSup c ↔ ∃ Z ∈ c, n ∈ Z :=
      Subgroup.mem_sSup_of_directedOn ⟨Q, hq⟩ hc.directedOn
    refine ⟨sSup c, ⟨⟨?_⟩, ?_⟩, fun _ hz => le_sSup hz⟩
    · intro n h g
      obtain ⟨Z, hz, hzn⟩ := (hmem n).1 h
      have : Z.Normal := (hs hz).1
      exact (hmem _).2 ⟨Z, hz, Subgroup.Normal.conj_mem n hzn g⟩
    · intro n h
      obtain ⟨Z, hz, hzn⟩ := (hmem n).1 h
      exact (hs hz).2 hzn
  obtain ⟨M, hle, hmax⟩ := zorn_le_nonempty₀ S chain H ⟨hn, hm⟩
  have : M.Normal := hmax.1.1
  have hclosed : IsClosed (M : Set G) := by
    have hsub : (M.topologicalClosure : Set G) ⊆ Uᶜ :=
      closure_minimal hmax.1.2 hu.isClosed_compl
    have hrev : M.topologicalClosure ≤ M :=
      hmax.2 ⟨M.is_normal_topologicalClosure, hsub⟩ M.le_topologicalClosure
    exact closure_subset_iff_isClosed.1 hrev
  refine ⟨⟨M, inferInstance, hclosed⟩, hle, ?_, ?_⟩
  · rintro ⟨x, hx, hxu⟩
    exact hmax.1.2 hx hxu
  · intro L hl hml
    exact hmax.2 ⟨L.normal, fun x hx hu' => hl ⟨x, hx, hu'⟩⟩ hml

variable [T2Space G] [LocallyCompactSpace G]

/-- A cluster subgroup of noncompact groups contains arbitrarily late terms. -/
private theorem frequent_le {K : ℕ → CN G} {L : CN G}
    (h : MapClusterPt L atTop K) (hn : ∀ i, ¬ IsCompact ((K i).grp : Set G)) :
    ∀ m : ℕ, ∃ i ≥ m, (K i).grp ≤ L.grp := by
  intro m
  by_contra bad
  let A (i : ℕ) : Set G := {x | x ∈ (K i).grp ∧ (m ≤ i → x ∉ L.grp)}
  have large (i : ℕ) (C : Set G) (hc : IsCompact C) : ∃ x ∈ A i, x ∉ C := by
    by_cases hi : m ≤ i
    · have hnl : ¬ (K i).grp ≤ L.grp := fun hle => bad ⟨i, hi, hle⟩
      obtain ⟨x, hx, hl, hout⟩ := escapeDifference (K i) L (hn i) hnl C hc
      exact ⟨x, ⟨hx, fun _ => hl⟩, hout⟩
    · have hnc : ¬ ((K i).grp : Set G) ⊆ C :=
        fun hsub => hn i (hc.of_isClosed_subset (K i).closed hsub)
      obtain ⟨x, hx, hout⟩ := Set.not_subset.1 hnc
      exact ⟨x, ⟨hx, fun hmi => (hi hmi).elim⟩, hout⟩
  obtain ⟨x, hx, hf⟩ := selectSeparated A large
  obtain ⟨V, hv, hsub, he⟩ := openAvoiding hf (L.grp : Set G)
  have hfreq : ∃ᶠ i in atTop, K i ∈ inside V :=
    mapClusterPt_iff_frequently.1 h _ ((openInside hv).mem_nhds hsub)
  obtain ⟨i, hi, hin⟩ := frequently_atTop.1 hfreq m
  exact (hx i).2 hi (he i (hin (hx i).1))

private theorem minimum (hc : IsCompact (Set.univ : Set (CN G))) :
    MinimumCondition G := by
  intro A hne hn
  by_contra hbad
  have step (a : A) : ∃ b : A, b.val.grp < a.val.grp := by
    by_contra hs
    exact hbad ⟨a.val, a.property, fun K hK hlt => hs ⟨⟨K, hK⟩, hlt⟩⟩
  obtain ⟨K₀, hk₀⟩ := hne
  let seqA : ℕ → A := Nat.rec ⟨K₀, hk₀⟩ fun _ a => Classical.choose (step a)
  let K (i : ℕ) : CN G := (seqA i).val
  have hdec : StrictAnti (fun i => (K i).grp) :=
    strictAnti_nat_of_succ_lt fun i => Classical.choose_spec (step (seqA i))
  obtain ⟨L, hL⟩ := cluster hc K
  have hbound (i : ℕ) : L.grp ≤ (K i).grp := by
    have miss : L ∉ hit ((K i).grp : Set G)ᶜ := by
      apply cluster_misses hL (K i).closed.isOpen_compl
      refine (eventually_ge_atTop i).mono ?_
      rintro j hij ⟨x, hx, hxc⟩
      exact hxc (hdec.antitone hij hx)
    intro x hx
    by_contra hnot
    exact miss ⟨x, hx, hnot⟩
  obtain ⟨i, _, hi⟩ := frequent_le hL (fun n => hn _ (seqA n).property) 0
  exact (hdec (Nat.lt_succ_self i)).not_ge (hi.trans (hbound (i + 1)))

/-- Only finitely many maximal members missing an open set can be noncompact. -/
private theorem finite_maximal (hc : IsCompact (Set.univ : Set (CN G)))
    {U : Set G} (hu : IsOpen U) :
    {M : CN G | maximalMiss U M ∧ ¬ IsCompact (M.grp : Set G)}.Finite := by
  let A : Set (CN G) := {M | maximalMiss U M ∧ ¬ IsCompact (M.grp : Set G)}
  change A.Finite
  by_contra hi
  let f : ℕ ↪ A := Set.Infinite.natEmbedding A hi
  let K (i : ℕ) : CN G := (f i).val
  have ha (i : ℕ) : maximalMiss U (K i) ∧ ¬ IsCompact ((K i).grp : Set G) :=
    (f i).property
  obtain ⟨L, hL⟩ := cluster hc K
  have hm : L ∉ hit U :=
    cluster_misses hL hu (Eventually.of_forall fun i => (ha i).1.1)
  have late (m : ℕ) : ∃ i ≥ m, K i = L := by
    obtain ⟨i, hi, hle⟩ := frequent_le hL (fun i => (ha i).2) m
    exact ⟨i, hi, cn_eq (le_antisymm hle ((ha i).1.2 L hm hle))⟩
  obtain ⟨i, _, hi⟩ := late 0
  obtain ⟨j, hij, hj⟩ := late (i+1)
  have he : i = j := f.injective (Subtype.ext (hi.trans hj.symm))
  exact (Nat.ne_of_lt hij) he

private theorem finiteAvoidance (hc : IsCompact (Set.univ : Set (CN G))) :
    FiniteAvoidance G := by
  classical
  intro U hu
  let A : Set (CN G) := {M | maximalMiss U M ∧ ¬ IsCompact (M.grp : Set G)}
  have ha : A.Finite := finite_maximal hc hu
  let D : Set G := {x | avoids U x ∧ ∀ M ∈ A, x ∉ M.grp}
  have bound : ∃ C : Set G, IsCompact C ∧ D ⊆ C := by
    by_contra hh
    have large (_ : ℕ) (C : Set G) (hC : IsCompact C) : ∃ x ∈ D, x ∉ C :=
      Set.not_subset.1 fun hs => hh ⟨C, hC, hs⟩
    obtain ⟨x, hx, hf⟩ := selectSeparated (fun _ => D) large
    have cover (i : ℕ) : ∃ K : CN G, x i ∈ K.grp ∧ K ∉ hit U := by
      let H := Subgroup.normalClosure ({x i} : Set G)
      have hH : (H : Set G) ⊆ Uᶜ := fun y hy => (hx i).1 y hy
      obtain ⟨K, hle, hm⟩ := enlarge hu H inferInstance hH
      have hin : x i ∈ H := Subgroup.subset_normalClosure (mem_singleton _)
      exact ⟨K, hle hin, hm.1⟩
    let K (i : ℕ) := Classical.choose (cover i)
    have hs (i : ℕ) : x i ∈ (K i).grp ∧ K i ∉ hit U :=
      Classical.choose_spec (cover i)
    obtain ⟨L, hL⟩ := cluster hc K
    have hm : L ∉ hit U :=
      cluster_misses hL hu (Eventually.of_forall fun i => (hs i).2)
    have miss : ∀ᶠ i in atTop, x i ∉ L.grp := by
      by_cases hl : IsCompact (L.grp : Set G)
      · exact eventuallyOutside hf hl
      · have hsub : (L.grp : Set G) ⊆ Uᶜ := fun y hy hyu => hm ⟨y, hy, hyu⟩
        obtain ⟨M, hle, hmax⟩ := enlarge hu L.grp L.normal hsub
        have hma : M ∈ A :=
          ⟨hmax, fun hmc => hl (hmc.of_isClosed_subset L.closed hle)⟩
        exact Eventually.of_forall fun i hi => (hx i).2 M hma (hle hi)
    obtain ⟨V, hv, hsub, he⟩ := openAvoiding hf (L.grp : Set G)
    have hfreq : ∃ᶠ i in atTop, K i ∈ inside V :=
      mapClusterPt_iff_frequently.1 hL _ ((openInside hv).mem_nhds hsub)
    exact hfreq (miss.mono fun i hi hkv => hi (he i (hkv (hs i).1)))
  obtain ⟨C, hC, hsub⟩ := bound
  refine ⟨C, ha.toFinset, hC, ?_, ?_⟩
  · intro K hk
    have hka : K ∈ A := ha.mem_toFinset.1 hk
    exact hka.1.1
  · intro x hv hx
    by_contra hn
    exact hx (hsub ⟨hv, fun K hk hmem => hn ⟨K, ha.mem_toFinset.2 hk, hmem⟩⟩)

end Necessity

/-- Compactness for the full hit-and-containment topology implies both criteria. -/
theorem necessary {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (hc : IsCompact (Set.univ : Set (CN G))) :
    MinimumCondition G ∧ FiniteAvoidance G := by
  exact ⟨Necessity.minimum hc, Necessity.finiteAvoidance hc⟩

end K862
