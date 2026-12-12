import K55.LaurentTower

noncomputable section
set_option autoImplicit false
namespace K55.Laurent
variable {K ι : Type} [Field K] {τ : ι → RingAut K}
  {E : Subfield K} {R : Subring K}

theorem ring_step {φ : K ≃+* K} (h : ∀ x ∈ R, φ x ∈ R)
    (t : K) (hφ : ∃ a ∈ R, a⁻¹ ∈ R ∧ φ t = a * t) :
    let S := Subring.closure ((R : Set K) ∪ {t, t⁻¹})
    ∀ x ∈ S, φ x ∈ S := by
  intro S
  change S ≤ S.comap φ.toRingHom
  apply Subring.closure_le.mpr
  have hr : R ≤ S := fun _ hx => Subring.subset_closure (Or.inl hx)
  have ht : t ∈ S := Subring.subset_closure (Or.inr (Or.inl rfl))
  have hi : t⁻¹ ∈ S := Subring.subset_closure (Or.inr (Or.inr rfl))
  obtain ⟨a,ha,hb,e⟩ := hφ
  intro x hx
  change φ x ∈ S
  rcases hx with hx | hx
  · exact hr (h x hx)
  · rcases hx with rfl | hx
    · rw [e]; exact S.mul_mem (hr ha) ht
    · have : x = t⁻¹ := hx
      rw [this,map_inv₀,e,mul_inv_rev]
      exact S.mul_mem hi (hr hb)

theorem Tower.ring_stable (H : Tower τ E R) (i : ι) (x : K) :
    τ i x ∈ R ↔ x ∈ R := by
  induction H generalizing x with
  | base E h =>
    change τ i x ∈ E ↔ x ∈ E
    constructor
    · intro hx
      exact (τ i).injective (h i _ hx) ▸ hx
    · intro hx
      rwa [h i _ hx]
  | @step E R prev t htr ha ih =>
    refine ⟨fun hx => ?_, ring_step (φ := τ i) (fun a _h => (ih a).mpr _h) t (ha i) x⟩
    have his (a : K) (h : a ∈ R) : (τ i).symm a ∈ R := (ih _).mp (by simpa)
    have hi : ∃ a ∈ R, a⁻¹ ∈ R ∧ (τ i).symm t = a * t := by
      obtain ⟨a,ha,hb,e⟩ := ha i
      refine ⟨(τ i).symm (a⁻¹), his _ hb, by rw [← map_inv₀,inv_inv]; exact his _ ha, ?_⟩
      apply (τ i).injective
      rw [map_mul, RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply,e,
        inv_mul_cancel_left₀]
      rintro rfl
      simp only [zero_mul] at e
      have h0 := (map_eq_zero_iff (τ i) (τ i).injective).mp e
      exact htr.ne_zero h0
    simpa using ring_step his t hi _ hx

theorem Tower.field_stable (H : Tower τ E R) (i : ι) (x : K) :
    τ i x ∈ E ↔ x ∈ E := by
  have inc (E : Subfield K) (R : Subring K) (H : Tower τ E R) : R ≤ E.toSubring := by
    induction H with
    | base => exact le_rfl
    | @step E R _ t _ _ ih =>
      apply Subring.closure_le.mpr
      intro x hx
      rcases hx with hx | hx
      · exact Subfield.subset_closure (Or.inl (ih hx))
      have ht : t ∈ Subfield.closure ((E : Set K) ∪ {t}) :=
        Subfield.subset_closure (Or.inr rfl)
      rcases hx with rfl | hx
      · exact ht
      · exact (show x = t⁻¹ from hx).symm ▸ Subfield.inv_mem _ ht
  induction H generalizing x with
  | base E h =>
    exact Tower.ring_stable (.base E h) i x
  | @step E R prev t htr ha ih =>
    let F := Subfield.closure ((E : Set K) ∪ {t})
    have hEF : E ≤ F := fun _ hx => Subfield.subset_closure (Or.inl hx)
    have ht : t ∈ F := Subfield.subset_closure (Or.inr rfl)
    obtain ⟨a,ha,_,e⟩ := ha i
    have st (φ : K ≃+* K) (h : ∀ x ∈ E, φ x ∈ E) (hφ : φ t ∈ F) : F ≤ F.comap φ.toRingHom := by
      apply Subfield.closure_le.mpr
      rintro y (hy|hy)
      · exact hEF (h _ hy)
      · exact (show y = t from hy).symm ▸ hφ
    constructor
    · intro hx
      have ht' : (τ i).symm t ∈ F := by
        have h := congrArg (τ i).symm e
        rw [RingEquiv.symm_apply_apply,map_mul] at h
        have h0 : a ≠ 0 := by
          rintro rfl
          rw [zero_mul,map_eq_zero_iff _ (τ i).injective] at e
          exact htr.ne_zero e
        have he : (τ i).symm t = ((τ i).symm a)⁻¹ * t := by
          apply (τ i).injective
          rw [map_mul, map_inv₀, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
            e, inv_mul_cancel_left₀ h0]
        rw [he]
        exact F.mul_mem (F.inv_mem (hEF ((ih _).mp (by simpa using (inc E R prev ha : a ∈ E))))) ht
      have h : (τ i).symm (τ i x) ∈ F := st (τ i).symm
        (fun a h => (ih _).mp (by simpa)) ht' hx
      rwa [RingEquiv.symm_apply_apply] at h
    · intro hx
      exact st (τ i) (fun y hy => (ih _).mpr hy) (by
        rw [e]; exact F.mul_mem (hEF (inc E R prev ha)) ht) hx

end K55.Laurent


