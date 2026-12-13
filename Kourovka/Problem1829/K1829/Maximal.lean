import K1829.Common
import K1829.SplitBasics

set_option autoImplicit false
namespace K1829
open Subgroup
variable {F : GClass} {G : Type} [Group G] [Finite G]

theorem coatom_abnormal {A : Subgroup G} (hm : IsCoatom A) (hn : ¬A.Normal) :
    Abnormal A := by
  intro g H hA hg
  by_cases he : A = H
  · subst H
    have hle : normalizer (A : Set G) ≤ A := by
      by_contra hl
      exact hn (normalizer_eq_top_iff.mp (hm.2 _ (lt_of_le_not_ge le_normalizer hl)))
    exact hle (mem_normalizer_fintype hg)
  · rw [hm.2 H (lt_of_le_of_ne hA he)]
    exact mem_top _

theorem frattini_factor [Group.IsSolvable G] [Nontrivial G] :
    ∃ (q : ℕ) (Q : Subgroup G), q.Prime ∧ Q.Normal ∧ IsPGroup q Q ∧ ¬ Q ≤ frattini G := by
  have hphi : frattini G ≠ ⊤ := by
    intro e
    exact bot_ne_top (frattini_nongenerating (G := G) (K := ⊥) (by rw [e,sup_top_eq]))
  have : Nontrivial (G ⧸ frattini G) := QuotientGroup.nontrivial_iff.mpr hphi
  let f := QuotientGroup.mk' (frattini G)
  have hs : Function.Surjective f := QuotientGroup.mk'_surjective _
  have hk : f.ker = frattini G := QuotientGroup.ker_mk' _
  let s : Set (Subgroup (G ⧸ frattini G)) := {M | M.Normal ∧ M ≠ ⊥}
  obtain ⟨D,hd,hmin⟩ := (Set.toFinite s).exists_minimal
    (show s.Nonempty from ⟨⊤, inferInstance, top_ne_bot⟩)
  have hD : D.Normal := hd.1
  have hne : D ≠ ⊥ := hd.2
  obtain ⟨⟨q,hq,hqd⟩,_⟩ := Split.minimal_pgroup hne
    (fun N n l b => le_antisymm l (hmin (show N ∈ s from ⟨n,b⟩) l))
  have : Fact q.Prime := ⟨hq⟩
  let N := D.comap f
  have hn : N.Normal := hD.comap f
  let ψ : N →* D := f.subgroupComap D
  have hψ : Function.Surjective ψ := by
    intro d
    obtain ⟨x,hx⟩ := hs d
    exact ⟨⟨x,show f x ∈ D from hx.symm ▸ d.property⟩, Subtype.ext hx⟩
  let P : Sylow q N := Classical.arbitrary _
  let Q := P.toSubgroup.map N.subtype
  have he : Q.map f = D := by
    apply le_antisymm (map_le_iff_le_comap.mpr (by rintro _ ⟨x,_,rfl⟩; exact x.property))
    intro x hx
    have hm : (⟨x,hx⟩ : D) ∈ P.mapSurjective hψ :=
      (P.mapSurjective hψ).maximal_isPGroup.le_of_ge
        (hqd.of_injective (⊤ : Subgroup D).subtype (Subgroup.subtype_injective _))
        le_top (mem_top _)
    obtain ⟨u,hu,eu⟩ := hm
    exact ⟨u, ⟨u,hu,rfl⟩, congrArg Subtype.val eu⟩
  have hN : N = Q ⊔ frattini G := by
    change D.comap f = _
    rw [← he, comap_map_eq, hk]
  have nQ : Q.Normal := by
    apply normalizer_eq_top_iff.mp
    apply frattini_nongenerating
    have H : normalizer (Q : Set G) ⊔ N = ⊤ := Sylow.normalizer_sup_eq_top P
    rw [hN, ← sup_assoc, sup_eq_left.mpr le_normalizer] at H
    exact H
  exact ⟨q,Q,hq,nQ,P.isPGroup.map _,fun h => hne
    (he.symm.trans ((Q.map_eq_bot_iff).mpr (by rwa [hk])))⟩

omit [Finite G] in
theorem coatom_missing {Q : Subgroup G} (h : ¬Q ≤ frattini G) :
    ∃ A : Subgroup G, IsCoatom A ∧ ¬Q ≤ A := by
  by_contra! he
  apply h
  unfold frattini Order.radical
  exact le_iInf fun A => le_iInf fun hA => he A hA

omit [Finite G] in
theorem Clean.subgroup (h : Clean F G) (S : Subgroup G) : Clean F S := by
  have : Group.IsSolvable G := h.1
  refine ⟨inferInstance, fun p hp hd => h.2.1 _ hp (hd.trans S.card_subgroup_dvd_card), ?_⟩
  intro p q hp hq hn x y hx hy
  have h1 := hx.map S.subtype
  have h2 := hy.map S.subtype
  rw [MonoidHom.map_zpowers] at h1 h2
  exact Subtype.ext (h.2.2 p q hp hq hn _ _ h1 h2).eq
end K1829
