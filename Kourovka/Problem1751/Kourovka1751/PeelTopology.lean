import Kourovka1751.Base

open Filter Topology Set
noncomputable section
namespace K1751
universe u
variable {G : Type u} [TopologicalSpace G]

/-- A discrete family of closed sets has closed union. -/
theorem peelClosed {s : Set G} {U : G → Set G}
    (hc : ∀ x ∈ s, IsClosed (U x))
    (hd : ∀ z : G, ∃ V ∈ 𝓝 z, ∀ x ∈ s, ∀ y ∈ s,
      (V ∩ U x).Nonempty → (V ∩ U y).Nonempty → x = y) :
    IsClosed {z | ∃ x ∈ s, z ∈ U x} := by
  apply isClosed_iff_frequently.mpr
  intro z hz
  obtain ⟨V, hV, hu⟩ := hd z
  have h := hz.and_eventually (eventually_mem_set.mpr hV)
  obtain ⟨v, ⟨x, hx, hv⟩, hv'⟩ := h.exists
  refine ⟨x, hx, isClosed_iff_frequently.mp (hc x hx) z ?_⟩
  apply h.mono
  rintro w ⟨⟨y, hy, hw⟩, hw'⟩
  obtain rfl := hu x hx y hy ⟨v, hv', hv⟩ ⟨w, hw', hw⟩
  exact hw

private theorem expSub {s t : Set G} (h : Expanded s) (ht : t ⊆ s) : Expanded t := by
  obtain ⟨U, ho, hd⟩ := h
  refine ⟨U, fun x hx ↦ ho x (ht hx), ?_⟩
  intro z
  obtain ⟨V, hV, hu⟩ := hd z
  exact ⟨V, hV, fun x hx y hy ↦ hu x (ht hx) y (ht hy)⟩

private theorem expClosed [T2Space G] {s : Set G} (h : Expanded s) : IsClosed s := by
  obtain ⟨U, ho, hd⟩ := h
  have eq : s = {z | ∃ x ∈ s, z ∈ ({x} : Set G)} := by ext; simp
  rw [eq]
  apply peelClosed (fun _ _ ↦ isClosed_singleton)
  intro z
  obtain ⟨V, hV, hu⟩ := hd z
  refine ⟨V, hV, ?_⟩
  rintro x hx y hy ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
  exact hu _ hx _ hy ⟨_, hv, (ho _ hx).2⟩ ⟨_, hw, (ho _ hy).2⟩

/-- Give a set of centers a closed neighborhood missing a prescribed closed set. -/
private theorem expAway [RegularSpace G] {s F : Set G} (h : Expanded s) (hf : IsClosed F)
    (he : Disjoint s F) :
    ∃ W : Set G, IsClosed W ∧ Disjoint W F ∧ ∀ x ∈ s, W ∈ 𝓝 x := by
  obtain ⟨U, ho, hd⟩ := h
  have ex (x : G) (hx : x ∈ s) :
      ∃ T ∈ 𝓝 x, IsClosed T ∧ T ⊆ U x ∩ Fᶜ :=
    exists_mem_nhds_isClosed_subset (inter_mem ((ho x hx).1.mem_nhds (ho x hx).2)
      (hf.isOpen_compl.mem_nhds (disjoint_left.mp he hx)))
  choose! T hn hc ht using ex
  refine ⟨{z | ∃ x ∈ s, z ∈ T x}, peelClosed hc ?_, ?_, ?_⟩
  · intro z
    obtain ⟨V, hV, hu⟩ := hd z
    refine ⟨V, hV, ?_⟩
    rintro x hx y hy ⟨v, hv, hv'⟩ ⟨w, hw, hw'⟩
    exact hu x hx y hy ⟨v, hv, (ht x hx hv').1⟩ ⟨w, hw, (ht y hy hw').1⟩
  · apply disjoint_left.mpr
    rintro z ⟨x, hx, hz⟩
    exact (ht x hx hz).2
  · intro x hx
    exact mem_of_superset (hn x hx) (fun _ hz ↦ ⟨x, hx, hz⟩)

variable [Group G] [IsTopologicalGroup G] [T2Space G]

private theorem expMerge {s t : Set G} (hs : Expanded s) (ht : Expanded t) :
    Expanded (s ∪ t) := by
  classical
  have ht' := expSub ht (sdiff_subset (s := t) (t := s))
  obtain ⟨A, hA, hdA, hnA⟩ := expAway hs (expClosed ht')
    (disjoint_left.mpr (fun _ h h' ↦ h'.2 h))
  obtain ⟨B, hB, hdB, hnB⟩ := expAway ht' hA hdA.symm
  obtain ⟨U, hoU, huU⟩ := hs
  obtain ⟨V, hoV, huV⟩ := ht'
  let W (x : G) := if x ∈ s then U x ∩ interior A else V x ∩ interior B
  refine ⟨W, ?_, ?_⟩
  · intro x hx
    by_cases h : x ∈ s
    · simp only [W, ite_eq_left h]
      exact ⟨(hoU x h).1.inter isOpen_interior,
        (hoU x h).2, mem_interior_iff_mem_nhds.mpr (hnA x h)⟩
    · have hy : x ∈ t \ s := ⟨hx.resolve_left h, h⟩
      simp only [W, ite_eq_right h]
      exact ⟨(hoV x hy).1.inter isOpen_interior,
        (hoV x hy).2, mem_interior_iff_mem_nhds.mpr (hnB x hy)⟩
  intro z
  by_cases hz : z ∈ B
  · obtain ⟨N, hN, hu⟩ := huV z
    refine ⟨N ∩ Aᶜ, inter_mem hN (hA.isOpen_compl.mem_nhds (disjoint_left.mp hdB hz)), ?_⟩
    have key {x : G} (hx : x ∈ s ∪ t) (hm : ((N ∩ Aᶜ) ∩ W x).Nonempty) :
        x ∈ t \ s ∧ (N ∩ V x).Nonempty := by
      obtain ⟨w, ⟨hw, ha⟩, hm'⟩ := hm
      unfold W at hm'
      split_ifs at hm' with h
      · exact (ha (interior_subset hm'.2)).elim
      · exact ⟨⟨hx.resolve_left h, h⟩, w, hw, hm'.1⟩
    intro x hx y hy mx my
    exact hu x (key hx mx).1 y (key hy my).1 (key hx mx).2 (key hy my).2
  · obtain ⟨N, hN, hu⟩ := huU z
    refine ⟨N ∩ Bᶜ, inter_mem hN (hB.isOpen_compl.mem_nhds hz), ?_⟩
    have key {x : G} (hm : ((N ∩ Bᶜ) ∩ W x).Nonempty) :
        x ∈ s ∧ (N ∩ U x).Nonempty := by
      obtain ⟨w, ⟨hw, hb⟩, hm'⟩ := hm
      unfold W at hm'
      split_ifs at hm' with h
      · exact ⟨h, w, hw, hm'.1⟩
      · exact (hb (interior_subset hm'.2)).elim
    intro x _ y _ mx my
    exact hu x (key mx).1 y (key my).1 (key mx).2 (key my).2

theorem peelMerge {s : Set G} (h : Expanded s) {f : G → G}
    (hc : Continuous f) (hi : Function.Injective f) : Expanded (s ∪ f ⁻¹' s) := by
  apply expMerge h
  obtain ⟨U, ho, hd⟩ := h
  refine ⟨fun x ↦ f ⁻¹' U (f x), ?_, ?_⟩
  · exact fun x hx ↦ ⟨(ho _ hx).1.preimage hc, (ho _ hx).2⟩
  intro z
  obtain ⟨V, hV, hu⟩ := hd (f z)
  refine ⟨f ⁻¹' V, hc.continuousAt.preimage_mem_nhds hV, ?_⟩
  rintro x hx y hy ⟨v, hv, hv'⟩ ⟨w, hw, hw'⟩
  exact hi (hu (f x) hx (f y) hy ⟨f v, hv, hv'⟩ ⟨f w, hw, hw'⟩)

private structure Separate (G : Type u) [TopologicalSpace G] where
  fst : Set G
  snd : Set G
  lc : IsClosed fst
  rc : IsClosed snd
  sep : Disjoint fst snd

omit [T2Space G] in
private theorem expExtend (K : Separate G) {s : Set G} (h : Expanded s) :
    ∃ L : Separate G, K.fst ⊆ L.fst ∧ K.snd ⊆ L.snd ∧
      ∀ x ∈ s, L.fst ∈ 𝓝 x ∨ L.snd ∈ 𝓝 x := by
  have h1 := expSub h (Set.sdiff_subset (s := s) (t := K.snd))
  obtain ⟨A, ac, ad, an⟩ := expAway h1 K.rc
    (disjoint_left.mpr fun _ hx ↦ hx.2)
  have leftD : Disjoint (K.fst ∪ A) K.snd := disjoint_union_left.mpr ⟨K.sep, ad⟩
  have h2 := expSub h (show s ∩ K.snd ⊆ s from inter_subset_left)
  have ds : Disjoint (s ∩ K.snd) (K.fst ∪ A) :=
    disjoint_left.mpr fun _ hx ↦ disjoint_left.mp leftD.symm hx.2
  obtain ⟨B, bc, bd, bn⟩ := expAway h2 (K.lc.union ac) ds
  refine ⟨⟨K.fst ∪ A, K.snd ∪ B, K.lc.union ac, K.rc.union bc,
    disjoint_union_right.mpr ⟨leftD, bd.symm⟩⟩, subset_union_left, subset_union_left, ?_⟩
  intro x hx
  by_cases hr : x ∈ K.snd
  · exact Or.inr (mem_of_superset (bn x ⟨hx, hr⟩) subset_union_right)
  · exact Or.inl (mem_of_superset (an x ⟨hx, hr⟩) subset_union_right)

/-- Refining two disjoint closed sets along the countably many layers separates
a point from the complement of any of its neighborhoods by a clopen set. -/
theorem peelClopen (cov : Covered (Set.univ : Set G)) {x : G} {U : Set G}
    (h : U ∈ 𝓝 x) : ∃ W : Set G, IsClopen W ∧ x ∈ W ∧ W ⊆ U := by
  classical
  obtain ⟨D, hd, hcov⟩ := cov
  let K₀ : Separate G := ⟨{x}, (interior U)ᶜ, isClosed_singleton, isOpen_interior.isClosed_compl,
    disjoint_left.mpr (by
      rintro y rfl
      exact fun hy ↦ hy (mem_interior_iff_mem_nhds.mpr h))⟩
  choose step hstep using fun (n : ℕ) (K : Separate G) ↦ expExtend K (hd n)
  let K : ℕ → Separate G := Nat.rec (motive := fun _ ↦ Separate G) K₀ step
  have ml : Monotone fun n ↦ (K n).fst :=
    monotone_nat_of_le_succ (fun n ↦ (hstep n (K n)).1)
  have mr : Monotone fun n ↦ (K n).snd :=
    monotone_nat_of_le_succ (fun n ↦ (hstep n (K n)).2.1)
  let L := ⋃ n, (K n).fst
  let R := ⋃ n, (K n).snd
  have dis : Disjoint L R := by
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨m, hm⟩ := mem_iUnion.mp hy
    obtain ⟨n, hn⟩ := mem_iUnion.mp hz
    exact disjoint_left.mp (K (max m n)).sep (ml (le_max_left m n) hm) (mr (le_max_right m n) hn)
  have nh (y : G) : L ∈ 𝓝 y ∨ R ∈ 𝓝 y := by
    obtain ⟨n, hn⟩ := hcov y (mem_univ _)
    have hn' : (K (n+1)).fst ∈ 𝓝 y ∨ (K (n+1)).snd ∈ 𝓝 y := (hstep n (K n)).2.2 y hn
    exact hn'.imp (fun a ↦ mem_of_superset a (subset_iUnion _ (n+1)))
      (fun a ↦ mem_of_superset a (subset_iUnion _ (n+1)))
  refine ⟨L, ⟨isOpen_compl_iff.mp ?_, ?_⟩, mem_iUnion.mpr ⟨0, show x ∈ ({x} : Set G) from rfl⟩, ?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact mem_of_superset ((nh y).resolve_left (fun h' ↦ hy (mem_of_mem_nhds h')))
      (fun _ hr ↦ disjoint_left.mp dis.symm hr)
  · apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact (nh y).resolve_right (fun h' ↦ disjoint_left.mp dis hy (mem_of_mem_nhds h'))
  · intro y hy
    apply interior_subset
    by_contra hn
    exact disjoint_left.mp dis hy (mem_iUnion.mpr ⟨0, show y ∈ (interior U)ᶜ from hn⟩)

end K1751
