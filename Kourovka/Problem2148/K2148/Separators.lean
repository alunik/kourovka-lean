import K2148.SeparatorList
import K2148.SeparatorIsolation

/-!
# Cancellation away from ten exceptional cosets

On each side at most two marks occur only on that side. At each corner
at most one shared mark can have unequal nearest-point sets from the
two other vertices. The three side lengths determine the position of
a mark shared by all three sides, so there is at most one such mark.
-/

namespace K2148.Cay
variable {G : Type} [Group G] {X Y : Cay G} {H : Subgroup G} {K : ℕ}

private theorem singleton_cover {α : Type} (P : α → Prop)
    (h : ∀ U V, P U → P V → U = V) :
    ∃ S : Finset α, S.card ≤ 1 ∧ ∀ U, P U → U ∈ S := by
  by_cases ex : ∃ U, P U
  · obtain ⟨U, hu⟩ := ex
    exact ⟨{U}, by simp, fun V hv => Finset.mem_singleton.mpr (h V U hv hu)⟩
  · exact ⟨∅, by simp, fun U hu => (ex ⟨U, hu⟩).elim⟩

/-- At most one mark on ab can be crossed but unmarked on ac.
Otherwise splicing at the later crossing preserves an earlier mark. -/
private theorem Forced.missed (hf : X.Forced Y H K) (hs : X.Shortcuts Y H) (a b c : G) :
    ∃ S : Finset (G ⧸ H), S.card ≤ 1 ∧ ∀ U, X.Separator Y K a b U ∧
      Y.Cross U a c ∧ ¬ X.Separator Y K a c U → U ∈ S := by
  refine singleton_cover _ ?_
  rintro U V ⟨hu, huc, nu⟩ ⟨hv, hvc, nv⟩
  rcases lt_trichotomy (Y.dist a U) (Y.dist a V) with lt | eq | gt
  · exact (nu (hf.transfer hs hu hv hvc lt)).elim
  · exact hf.dist_injective hs hu hv eq
  · exact (nv (hf.transfer hs hv hu huc gt)).elim

/-- Marks occurring on ab alone are covered by the two possible
directions of splicing, with the short side treated separately. -/
private theorem Forced.unshared (hf : X.Forced Y H K) (hs : X.Shortcuts Y H) (a b c : G) :
    ∃ S : Finset (G ⧸ H), S.card ≤ 2 ∧ ∀ U, U ∉ S → X.Separator Y K a b U →
      X.Separator Y K a c U ∨ X.Separator Y K b c U := by
  classical
  by_cases hd : 1 < Y.d a b
  · obtain ⟨S, hS, h₁⟩ := hf.missed hs a b c
    obtain ⟨T, hT, h₂⟩ := hf.missed hs b a c
    refine ⟨S ∪ T, (Finset.card_union_le S T).trans (by omega), ?_⟩
    intro U hU hu
    by_contra! h
    apply hU
    rcases hf.other hs hu hd c with h' | h'
    · exact Finset.mem_union.mpr (.inl (h₁ U ⟨hu, h', h.1⟩))
    · exact Finset.mem_union.mpr (.inr (h₂ U ⟨hu.symm, h', h.2⟩))
  · have uniq (U V : G ⧸ H) (hu : X.Separator Y K a b U)
        (hv : X.Separator Y K a b V) : U = V := by
      have h₁ := hf.cross hs hu
      have h₂ := hf.cross hs hv
      unfold Cross at h₁ h₂
      exact hf.dist_injective hs hu hv (by omega)
    obtain ⟨S, hS, h⟩ := singleton_cover (X.Separator Y K a b) uniq
    exact ⟨S, by omega, fun U hU hu => (hU (h U hu)).elim⟩

/-- All but the last mark shared at a corner have the same nearest
points from the two other vertices. -/
private theorem Forced.unequal (hf : X.Forced Y H K) (hs : X.Shortcuts Y H) (a b c : G) :
    ∃ S : Finset (G ⧸ H), S.card ≤ 1 ∧ ∀ U, X.Separator Y K a b U ∧
      X.Separator Y K a c U ∧ ¬ (∀ y, Y.Nearest b U y ↔ Y.Nearest c U y) → U ∈ S := by
  refine singleton_cover _ ?_
  rintro U V ⟨hu, hu', nu⟩ ⟨hv, hv', nv⟩
  rcases lt_trichotomy (Y.dist a U) (Y.dist a V) with lt | eq | gt
  · exact (nu (hf.splice_iff hs hu hu' hv hv' lt)).elim
  · exact hf.dist_injective hs hu hv eq
  · exact (nv (hf.splice_iff hs hv hv' hu hu' gt)).elim

private theorem Forced.corner (hf : X.Forced Y H K) (hs : X.Shortcuts Y H) (a b c : G) :
    ∃ S : Finset (G ⧸ H), S.card ≤ 3 ∧ ∀ U, U ∉ S → X.Separator Y K a b U →
      (X.Separator Y K a c U ∨ X.Separator Y K b c U) ∧
      (X.Separator Y K a c U → ∀ y, Y.Nearest b U y ↔ Y.Nearest c U y) := by
  classical
  obtain ⟨S, hS, h₁⟩ := hf.unshared hs a b c
  obtain ⟨T, hT, h₂⟩ := hf.unequal hs a b c
  refine ⟨S ∪ T, (Finset.card_union_le S T).trans (by omega), ?_⟩
  intro U hU hu
  rw [Finset.mem_union, not_or] at hU
  refine ⟨h₁ U hU.1 hu, ?_⟩
  intro hu'
  exact Classical.byContradiction fun h => hU.2 (h₂ U ⟨hu, hu', h⟩)

private theorem Forced.triple (hf : X.Forced Y H K) (hs : X.Shortcuts Y H) (a b c : G) :
    ∃ S : Finset (G ⧸ H), S.card ≤ 1 ∧ ∀ U, X.Separator Y K a b U ∧
      X.Separator Y K b c U ∧ X.Separator Y K c a U → U ∈ S := by
  refine singleton_cover _ ?_
  rintro U V ⟨hu, hu', hu''⟩ ⟨hv, hv', hv''⟩
  have h₁ := hf.cross hs hu
  have h₂ := hf.cross hs hu'
  have h₃ := hf.cross hs hu''
  have h₄ := hf.cross hs hv
  have h₅ := hf.cross hs hv'
  have h₆ := hf.cross hs hv''
  unfold Cross at h₁ h₂ h₃ h₄ h₅ h₆
  exact hf.dist_injective hs hu hv (by omega)

/-- Outside a set of at most ten cosets, every boundary mark belongs
to a pair with cancelling nearest-point data in boundary orientation. -/
theorem Forced.exceptions (hf : X.Forced Y H K) (hs : X.Shortcuts Y H) (a b c : G) :
    ∃ S : Finset (G ⧸ H), S.card ≤ 10 ∧ ∀ U, U ∉ S →
      (X.Separator Y K a b U ∨ X.Separator Y K b c U ∨ X.Separator Y K c a U) →
      X.Cancels Y K a b c U ∨ X.Cancels Y K b c a U ∨ X.Cancels Y K c a b U := by
  classical
  obtain ⟨A, hA, ha⟩ := hf.corner hs a b c
  obtain ⟨B, hB, hb⟩ := hf.corner hs b c a
  obtain ⟨C, hC, hc⟩ := hf.corner hs c a b
  obtain ⟨T, hT, ht⟩ := hf.triple hs a b c
  refine ⟨A ∪ B ∪ C ∪ T, ?_, ?_⟩
  · have h₁ := Finset.card_union_le A B
    have h₂ := Finset.card_union_le (A ∪ B) C
    have h₃ := Finset.card_union_le (A ∪ B ∪ C) T
    omega
  intro U hU h
  simp only [Finset.mem_union, not_or] at hU
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hU
  by_cases hab : X.Separator Y K a b U
  · by_cases hbc : X.Separator Y K b c U
    · have nca : ¬ X.Separator Y K c a U := fun hca => h₄ (ht U ⟨hab, hbc, hca⟩)
      exact .inr (.inl ⟨hbc, hab.symm, nca, (hb U h₂ hbc).2 hab.symm⟩)
    · have hac := (ha U h₁ hab).1.resolve_right hbc
      exact .inl ⟨hab, hac, hbc, (ha U h₁ hab).2 hac⟩
  · have hbc : X.Separator Y K b c U := by
      rcases h.resolve_left hab with hbc | hca
      · exact hbc
      · exact ((hc U h₃ hca).1.resolve_right hab).symm
    have hca := (hb U h₂ hbc).1.resolve_left fun hba => hab hba.symm
    exact .inr (.inr ⟨hca, hbc.symm, hab, (hc U h₃ hca).2 hbc.symm⟩)

end K2148.Cay
