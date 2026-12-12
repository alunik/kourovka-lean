import K55.Bad
import K55.LaurentFacts

/-! Moving the coefficient tower through an embedding. -/
noncomputable section
set_option autoImplicit false
namespace K55.Laurent
variable {K L ι : Type} [Field K] [Field L] {τ : ι → RingAut K}
    {E : Subfield K} {R : Subring K} (j : L →+* K)

lemma pull_trans (x : L) (h : Transcendental E (j x)) :
    Transcendental (E.comap j) x := by
  let f : E.comap j →+* E := (j.comp (E.comap j).subtype).codRestrict E (fun y => y.property)
  exact h.of_ringHom_of_comp_eq f j f.injective rfl

lemma pull_field (x : L) (he : (E : Set K) ⊆ Set.range j) :
    (Subfield.closure ((E : Set K) ∪ {j x})).comap j =
      Subfield.closure ((E.comap j : Set L) ∪ {x}) := by
  have hE : j '' (E.comap j : Set L) = (E : Set K) :=
    Set.image_preimage_eq_of_subset he
  rw [← Subfield.comap_map j (Subfield.closure ((E.comap j : Set L) ∪ {x})),
    RingHom.map_field_closure,Set.image_union,hE,Set.image_singleton]

lemma pull_ring (x : L) (hr : (R : Set K) ⊆ Set.range j) :
    (Subring.closure ((R : Set K) ∪ {j x,(j x)⁻¹})).comap j =
      Subring.closure ((R.comap j : Set L) ∪ {x,x⁻¹}) := by
  have hR : j '' (R.comap j : Set L) = (R : Set K) :=
    Set.image_preimage_eq_of_subset hr
  let S := Subring.closure ((R.comap j : Set L) ∪ {x,x⁻¹})
  have h : (S.map j).comap j = S := Subring.comap_map_eq_self_of_injective j.injective S
  symm
  refine h.symm.trans ?_
  unfold S
  rw [RingHom.map_closure, Set.image_union,hR,Set.image_insert_eq,Set.image_singleton,map_inv₀]

lemma pull_scale {s : RingAut L} {u : RingAut K} {x : L}
    (hs : ∀ a, j (s a) = u (j a)) (hr : (R : Set K) ⊆ Set.range j)
    (h : ∃ a ∈ R, a⁻¹ ∈ R ∧ u (j x) = a * j x) :
    ∃ a ∈ R.comap j, a⁻¹ ∈ R.comap j ∧ s x = a * x := by
  obtain ⟨a,ha,hb,e⟩ := h
  obtain ⟨b,rfl⟩ := hr ha
  exact ⟨b,ha,by change j b⁻¹ ∈ R; rwa [map_inv₀],
    j.injective (by rw [hs,e,map_mul])⟩

theorem Tower.pull (H : Tower τ E R) (σ : ι → RingAut L)
    (hs : ∀ i a, j (σ i a) = τ i (j a)) (he : (E : Set K) ⊆ Set.range j) :
    Tower σ (E.comap j) (R.comap j) := by
  induction H with
  | base E h =>
    apply Tower.base
    exact fun i a ha => j.injective ((hs i a).trans (h _ _ ha))
  | @step E R H t ht ha ih =>
    have he' : (E : Set K) ⊆ Set.range j := fun _ h => he (Subfield.subset_closure (Or.inl h))
    have hr : (R : Set K) ⊆ Set.range j := fun _ h => he' (H.inc h)
    obtain ⟨x,rfl⟩ := he (show t ∈ Subfield.closure ((E : Set K) ∪ {t}) from
      Subfield.subset_closure (Or.inr rfl))
    rw [pull_field j x he',pull_ring j x hr]
    exact Tower.step (ih he') x (pull_trans j x ht) (fun i => pull_scale j (hs i) hr (ha i))

end K55.Laurent


