import K862.Limit

/-! Normal generation and the minimum condition give upper Vietoris convergence. -/

set_option autoImplicit false
open Set Filter Topology
universe u
namespace K862

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {p : Ultrafilter (CN G)} {O : Set G}

/-- Compact errors outside a neighborhood of the limit are negligible. -/
private theorem miss_compact_diff (ho : IsOpen O) (hl : lowerLimit p ∈ inside O)
    {C : Set G} (hc : IsCompact C) : hit (C \ O) ∉ p := by
  apply compact_hit_notMem (hc.diff ho)
  intro x hx hxL
  exact hx.2 (hl hxL)

/-- Minimality lets us choose a witness outside every prescribed finite list.
All the incidence conditions here hold on the same member of the ultrafilter. -/
private theorem escape_in_minimal (ho : IsOpen O) (hl : lowerLimit p ∈ inside O)
    (H : CN G) (hh : hit ((H.grp : Set G) \ O) ∈ p)
    (hmin : ∀ K : CN G, K.grp < H.grp → hit ((K.grp : Set G) \ O) ∉ p)
    {U : Set G} (hu : hit U ∉ p) (C : Set G) (F : Finset (CN G))
    (hc : IsCompact C) (hf : ∀ K ∈ F, K.grp < H.grp) :
    ∃ x ∈ {x : G | x ∈ H.grp ∧ x ∉ O ∧ avoids U x}, x ∉ C ∧ ∀ K ∈ F, x ∉ K.grp := by
  have h₁ : ∀ᶠ L in (p : Filter (CN G)), L ∈ hit ((H.grp : Set G) \ O) := hh
  have h₂ : ∀ᶠ L in (p : Filter (CN G)), L ∉ hit U :=
    Ultrafilter.compl_mem_iff_notMem.mpr hu
  have h₃ : ∀ᶠ L in (p : Filter (CN G)), L ∉ hit (C \ O) :=
    Ultrafilter.compl_mem_iff_notMem.mpr (miss_compact_diff ho hl hc)
  have h₄ : ∀ᶠ L in (p : Filter (CN G)), ∀ K ∈ F, L ∉ hit ((K.grp : Set G) \ O) := by
    apply (eventually_all_finset F).mpr
    exact fun K hk => Ultrafilter.compl_mem_iff_notMem.mpr (hmin K (hf K hk))
  obtain ⟨L, ⟨x, hx, hxH, hxO⟩, hU, hC, hF⟩ := (h₁.and (h₂.and (h₃.and h₄))).exists
  let : L.grp.Normal := L.normal
  have hle : Subgroup.normalClosure ({x} : Set G) ≤ L.grp :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hx)
  refine ⟨x, ⟨hxH, hxO, ?_⟩, fun h => hC ⟨x, hx, h, hxO⟩, ?_⟩
  · exact fun y hy hyU => hU ⟨y, hle hy, hyU⟩
  · exact fun K hk hxK => hF K hk ⟨x, hx, hxK, hxO⟩

/-- Every open set containing the lower limit contains a large family of groups. -/
theorem inside_mem_of_lowerLimit (hm : MinimumCondition G) (hd : GenerationDensity G)
    (ho : IsOpen O) (hl : lowerLimit p ∈ inside O) : inside O ∈ p := by
  by_contra h
  let A : Set (CN G) := {K | hit ((K.grp : Set G) \ O) ∈ p}
  have ha : A.Nonempty := by
    let T : CN G := ⟨⊤, inferInstance, by rw [Subgroup.coe_top]; exact isClosed_univ⟩
    refine ⟨T, ?_⟩
    have he : (inside O)ᶜ ∈ (p : Filter (CN G)) :=
      Ultrafilter.compl_mem_iff_notMem.mpr h
    apply Filter.mem_of_superset he
    intro L hL
    obtain ⟨x, hx, hxO⟩ := Set.not_subset.mp (show ¬ (L.grp : Set G) ⊆ O from hL)
    exact ⟨x, hx, Subgroup.mem_top x, hxO⟩
  have hn : ∀ K ∈ A, ¬ IsCompact (K.grp : Set G) :=
    fun K hk hc => miss_compact_diff ho hl hc hk
  obtain ⟨H, hh, hminimal⟩ := hm A ha hn
  have hmin : ∀ K : CN G, K.grp < H.grp → hit ((K.grp : Set G) \ O) ∉ p :=
    fun K hlt hk => hminimal K hk hlt
  have hsub : (H.grp : Set G) ⊆ (lowerLimit p).grp := by
    intro z hz
    by_contra hnot
    obtain ⟨U, hu, hzu, hmiss⟩ := not_approximated (p := p) (x := z) hnot
    let S := {x : G | x ∈ H.grp ∧ x ∉ O ∧ avoids U x}
    have hdense := hd H S (fun _ hx => hx.1) (escape_in_minimal ho hl H hh hmin hmiss)
    obtain ⟨y, hy, x, hx, hxy⟩ := mem_closure_iff.mp (hdense hz) U hu hzu
    exact hx.2.2 y hxy hy
  obtain ⟨K, x, _, hxH, hxO⟩ := Ultrafilter.nonempty_of_mem
    (show hit ((H.grp : Set G) \ O) ∈ p from hh)
  exact hxO (hl (hsub hxH))

/-- The two intrinsic hypotheses suffice for compactness in the full E-topology. -/
theorem sufficient (hm : MinimumCondition G) (hd : GenerationDensity G) :
    IsCompact (Set.univ : Set (CN G)) := by
  apply isCompact_iff_ultrafilter_le_nhds.mpr
  intro p _
  refine ⟨lowerLimit p, Set.mem_univ _, ?_⟩
  change (p : Filter (CN G)) ≤ @nhds (CN G) (TopologicalSpace.generateFrom (subbase G))
    (lowerLimit p)
  rw [TopologicalSpace.nhds_generateFrom]
  apply le_iInf₂
  rintro B ⟨hb, U, ho, rfl | rfl⟩
  · apply le_principal_iff.mpr
    obtain ⟨x, hx, hxU⟩ := hb
    exact (mem_lowerLimit.mp hx) U ho hxU
  · exact le_principal_iff.mpr (inside_mem_of_lowerLimit hm hd ho hb)

end K862
