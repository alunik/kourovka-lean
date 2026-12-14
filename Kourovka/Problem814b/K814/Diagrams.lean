import K814.Closed

/-! # Countably many marked finitely generated nilpotent groups -/

namespace K814

/-- A marking records all relations among an ordered tuple via its kernel. -/
def Charts (n : ℕ) : Set (Subgroup (FreeGroup (Fin n))) :=
  {N | ∃ (G : Type) (_ : Group G) (_ : Group.IsNilpotent G)
    (f : FreeGroup (Fin n) →* G), f.ker = N}

/-- For a map into a locally nilpotent group, use the finitely generated range. -/
theorem chart_mem {G : Type} [Group G] (h : LN G) {n : ℕ}
    (f : FreeGroup (Fin n) →* G) : f.ker ∈ Charts n := by
  have hfg : f.range.FG := Group.fg_of_surjective f.rangeRestrict_surjective
  exact ⟨f.range, inferInstance, h.2 f.range hfg, f.rangeRestrict, f.ker_rangeRestrict⟩

/-- At fixed class bound c every chart is the preimage of a subgroup of the
free nilpotent quotient on n letters. Such a subgroup has a finite generating set. -/
private theorem count_above_lower
    (noeth : ∀ {G : Type} [Group G] [Group.FG G] [Group.IsNilpotent G]
      (S : Subgroup G), S.FG)
    (n c : ℕ) :
    {N : Subgroup (FreeGroup (Fin n)) |
      (⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries c ≤ N}.Countable := by
  let F := FreeGroup (Fin n)
  let L := (⊤ : Subgroup F).lowerCentralSeries c
  let π := QuotientGroup.mk' L
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective L
  have hk : π.ker = L := QuotientGroup.ker_mk' L
  have : Countable (F ⧸ L) := hπ.countable
  have : Group.FG (F ⧸ L) := Group.fg_of_surjective hπ
  have : Group.IsNilpotent (F ⧸ L) := by
    apply Subgroup.nilpotent_iff_lowerCentralSeries.mpr
    refine ⟨c, ?_⟩
    rw [← Subgroup.map_top_of_surjective π hπ, ← Subgroup.map_lowerCentralSeries]
    exact (Subgroup.map_eq_bot_iff _).mpr hk.ge
  let code (S : Set (F ⧸ L)) := (Subgroup.closure S).comap π
  refine (Set.Countable.ofPred_finite.image code).mono ?_
  intro N hN
  obtain ⟨S, hS, hfin⟩ := (Subgroup.fg_iff _).mp (noeth (N.map π))
  refine ⟨S, hfin, ?_⟩
  unfold code
  rw [hS]
  exact Subgroup.comap_map_eq_self (hk.le.trans hN)

/-- Countably many class bounds suffice for all nilpotent targets. -/
theorem chart_count
    (noeth : ∀ {G : Type} [Group G] [Group.FG G] [Group.IsNilpotent G]
      (S : Subgroup G), S.FG)
    (n : ℕ) : (Charts n).Countable := by
  refine (Set.countable_iUnion (count_above_lower noeth n)).mono ?_
  rintro N ⟨G, gG, hn, f, rfl⟩
  obtain ⟨c, hc⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries f.range).mp inferInstance
  refine Set.mem_iUnion.mpr ⟨c, ?_⟩
  change (⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries c ≤ f.ker
  rw [← Subgroup.map_eq_bot_iff, Subgroup.map_lowerCentralSeries, Subgroup.map_top]
  exact hc

end K814
