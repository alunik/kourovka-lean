import K55.TowerMap

/-! An induction principle which changes the ambient field at each step. -/
noncomputable section
set_option autoImplicit false
namespace K55
open Laurent

def lower {K : Type} [Field K] {τ : Bool → RingAut K} {E : Subfield K}
    {R : Subring K} (H : Tower τ E R) (i : Bool) : RingAut E :=
  restrictAut E (τ i) (H.field_stable i)

abbrev Raise {K : Type} [Field K] (R : Subring K) (t : K) :=
  Subring.closure ((R : Set K) ∪ {t,t⁻¹})

def OneStep : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] {τ : Bool → RingAut K} {E : Subfield K}
    {R : Subring K} (H : Tower τ E R) (t : K), Transcendental E t →
    (∀ i, ∃ a ∈ R, a⁻¹ ∈ R ∧ τ i t = a * t) →
    Subfield.closure ((E : Set K) ∪ {t}) = ⊤ →
    Bad (Raise R t) (τ false) (τ true) →
    Bad (R.comap E.subtype) (lower H false) (lower H true)

variable {Ω : Type} [Field Ω] {τ : Bool → RingAut Ω} {E : Subfield Ω} {R : Subring Ω}

theorem tower_induction (step : OneStep) (H : Tower τ E R)
    {K : Type} [Field K] [CharZero K] (j : K →+* Ω) (σ : Bool → RingAut K)
    (hs : ∀ i a, j (σ i a) = τ i (j a)) (he : (E : Set Ω) = Set.range j)
    (B : Bad (R.comap j) (σ false) (σ true)) : False := by
  induction H generalizing K with
  | base E h =>
    have hf (i : Bool) (x : K) : σ i x = x :=
      j.injective ((hs _ _).trans (h _ _ (he.ge (Set.mem_range_self x))))
    exact bad_linear B (hf false) (hf true)
  | @step E R H t ht ha ih =>
    have he' : (E : Set Ω) ⊆ Set.range j := fun _ h => he.le (Subfield.subset_closure (Or.inl h))
    have hr : (R : Set Ω) ⊆ Set.range j := fun _ h => he' (H.inc h)
    obtain ⟨x,rfl⟩ := he.le (show t ∈ Subfield.closure ((E : Set Ω) ∪ {t}) from
      Subfield.subset_closure (Or.inr rfl))
    have hp := H.pull j σ hs he'
    have htop : Subfield.closure ((E.comap j : Set K) ∪ {x}) = ⊤ := by
      rw [← pull_field j x he']
      apply top_unique
      intro y _
      exact he.ge (Set.mem_range_self y)
    rw [pull_ring j x hr] at B
    have B' := step hp x (pull_trans j x ht) (fun i => pull_scale j (hs i) hr (ha i)) htop B
    let k : E.comap j →+* Ω := j.comp (E.comap j).subtype
    have hk : (E : Set Ω) = Set.range k := by
      ext a
      constructor
      · intro h
        obtain ⟨y,rfl⟩ := he' h
        exact ⟨⟨y,h⟩,rfl⟩
      · rintro ⟨y,rfl⟩
        exact y.property
    exact ih k (lower hp) (fun i y => hs i y.val) hk B'

theorem no_bad [CharZero Ω] (step : OneStep) (H : Tower τ ⊤ R)
    (B : Bad R (τ false) (τ true)) : False :=
  tower_induction step H (RingHom.id Ω) τ (fun _ _ => rfl)
    (by ext x; exact ⟨fun _ => ⟨x,rfl⟩,fun _ => trivial⟩) B

end K55


