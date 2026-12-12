import Roman.Noeth

namespace Roman
open Subgroup

variable {G : Type*} [Group G]

lemma commute_mod {N : Subgroup G} [N.Normal] {x y : G} :
    Commute (QuotientGroup.mk' N x) (QuotientGroup.mk' N y) ↔ x*y*x⁻¹*y⁻¹ ∈ N := by
  change QuotientGroup.mk' N x * QuotientGroup.mk' N y =
    QuotientGroup.mk' N y * QuotientGroup.mk' N x ↔ _
  rw [← map_mul, ← map_mul]
  have h : x*y*x⁻¹*y⁻¹ = x*y / (y*x) := by simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]
  rw [h]
  exact QuotientGroup.eq_iff_div_mem

lemma comm_in_layer (A : Subgroup (G ⧸ radical G)) [ha : IsMulCommutative A]
    {x y : G} (hx : QuotientGroup.mk' (radical G) x ∈ A)
    (hy : QuotientGroup.mk' (radical G) y ∈ A) : x*y*x⁻¹*y⁻¹ ∈ radical G :=
  commute_mod.mp ((le_centralizer_iff_isMulCommutative.mpr ha hy) _ hx)

/-- Impose the commutation relations of finitely many lifted generators in a
quotient with Noetherian kernel. The same relations hold for any larger kernel. -/
lemma commuting_lift (A : Subgroup (G ⧸ radical G)) [IsMulCommutative A]
    (S : Subgroup G) (hs : S.FG) (he : S.map (QuotientGroup.mk' (radical G)) ≤ A) :
    ∃ N : Subgroup G, N.Normal ∧ Noeth N ∧
      ∀ M : Subgroup G, ∀ [M.Normal], N ≤ M → IsMulCommutative (S.map (QuotientGroup.mk' M)) := by
  obtain ⟨s,rfl,fs⟩ := S.fg_iff.mp hs
  let c : G × G → G := fun p => p.1*p.2*p.1⁻¹*p.2⁻¹
  have hk : c '' (s ×ˢ s) ⊆ radical G := by
    rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    exact comm_in_layer A (he ⟨x,subset_closure hx,rfl⟩) (he ⟨y,subset_closure hy,rfl⟩)
  obtain ⟨N,n,hN,e⟩ := cover_finite ((fs.prod fs).image c) hk
  refine ⟨N,n,hN,?_⟩
  intro M inst h
  rw [MonoidHom.map_closure]
  apply Subgroup.isMulCommutative_closure
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _
  exact commute_mod.mpr (h (e ⟨(x,y),⟨hx,hy⟩,rfl⟩))

lemma local_noeth (A : Subgroup (G ⧸ radical G)) [IsMulCommutative A]
    (S : Subgroup G) (hs : S.FG) (he : S ≤ A.comap (QuotientGroup.mk' (radical G))) :
    Noeth S := by
  obtain ⟨N,n,hN,e⟩ := commuting_lift A S hs (map_le_iff_le_comap.mpr he)
  apply noeth_extension (QuotientGroup.mk' N)
  · exact noeth_abelian _ (fg_map _ hs) (e N le_rfl)
  · rwa [QuotientGroup.ker_mk']

/-- Take a finitely generated lift of an invariant subgroup, leaving the
kernel out of the lift. -/
lemma lift_generators {Q : Type*} [Group Q] (q : G →* Q) (hq : Function.Surjective q)
    (T : Subgroup Q) (hf : T.FG) :
    ∃ S : Subgroup G, S.FG ∧ S.map q = T := by
  have e : (T.comap q).map q = T := map_comap_eq_self (by rw [MonoidHom.range_eq_top.mpr hq]; exact le_top)
  obtain ⟨s,_,fs,eq⟩ := fg_lift (S := T.comap q) q (by rwa [e])
  exact ⟨closure s, (Subgroup.fg_iff _).mpr ⟨s,rfl,fs⟩,eq.trans e⟩

lemma comap_normalizes {Q : Type*} [Group Q] (q : G →* Q) (T : Subgroup Q)
    {t : G} (h : q t ∈ normalizer (T : Set Q)) : t ∈ normalizer ((T.comap q) : Set G) := by
  rw [mem_normalizer_iff] at *
  intro x
  rw [mem_comap, mem_comap, map_mul, map_mul, map_inv]
  exact h (q x)

end Roman
