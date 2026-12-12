import K55.LaurentIndependent

/-! Comparison of denominators after taking a fixed field. -/

noncomputable section
namespace K55.Laurent

open Polynomial

variable {K ι A : Type} [Field K] [CommGroup A]

theorem clear_laurent {R : Subring K} {t a : K} (ht : t ≠ 0)
    (ha : a ∈ Subring.closure ((R : Set K) ∪ {t, t⁻¹})) :
    ∃ (n : ℕ) (p : Polynomial R), a * t ^ n = aeval t p := by
  induction ha using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | rfl | rfl
    · exact ⟨0,C ⟨x,hx⟩, by rw [pow_zero,mul_one,aeval_C]; rfl⟩
    · exact ⟨0,X,by rw [pow_zero,mul_one,aeval_X]⟩
    · exact ⟨1,1,by rw [pow_one,inv_mul_cancel₀ ht,map_one]⟩
  | zero => exact ⟨0,0,by rw [zero_mul,map_zero]⟩
  | one => exact ⟨0,1,by rw [pow_zero,one_mul,map_one]⟩
  | neg x _ hx =>
    obtain ⟨n,p,hp⟩ := hx
    exact ⟨n,-p,by rw [neg_mul,hp,map_neg]⟩
  | add x y _ _ hx hy =>
    obtain ⟨n,p,hp⟩ := hx
    obtain ⟨m,q,hq⟩ := hy
    refine ⟨n+m,p * X ^ m + q * X ^ n,?_⟩
    rw [map_add,map_mul,map_mul,aeval_X_pow,aeval_X_pow,← hp,← hq,pow_add]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨n,p,hp⟩ := hx
    obtain ⟨m,q,hq⟩ := hy
    exact ⟨n+m,p*q,by rw [map_mul,← hp,← hq,pow_add,mul_mul_mul_comm]⟩

/-- A single nonzero coefficient of a Laurent denominator remains a
denominator for all lower-field inputs. -/
theorem compare_one {E : Subfield K} {R : Subring K} (hR : R ≤ E.toSubring)
    {t a : K} (ht : Transcendental E t) (ht₀ : t ≠ 0)
    (ha : a ∈ Subring.closure ((R : Set K) ∪ {t, t⁻¹})) (ha₀ : a ≠ 0) :
    ∃ b ∈ R, b ≠ 0 ∧ ∀ x ∈ E,
      a * x ∈ Subring.closure ((R : Set K) ∪ {t, t⁻¹}) → b * x ∈ R := by
  obtain ⟨n,p,hp⟩ := clear_laurent ht₀ ha
  have hp₀ : p ≠ 0 := by
    intro h
    rw [h,map_zero] at hp
    exact mul_ne_zero ha₀ (pow_ne_zero _ ht₀) hp
  refine ⟨p.leadingCoeff.val,p.leadingCoeff.property,
    fun h => leadingCoeff_ne_zero.mpr hp₀ (Subtype.ext h),?_⟩
  intro x hx hax
  obtain ⟨m,q,hq⟩ := clear_laurent ht₀ hax
  let ι : R →+* E := R.subtype.codRestrict E (fun y => hR y.property)
  have he (p : Polynomial R) : aeval t p = aeval t (p.map ι) :=
    aeval_eq_aeval_map (show (algebraMap E K).comp ι = algebraMap R K from rfl) p t
  let x' : E := ⟨x,hx⟩
  have hid : (p * X ^ m).map ι * C x' = (q * X ^ n).map ι := by
    apply (transcendental_iff_injective.mp ht)
    rw [map_mul,aeval_C,← he,← he,map_mul,map_mul,aeval_X_pow,aeval_X_pow,← hp,← hq]
    change a * t ^ n * t ^ m * x = a * x * t ^ m * t ^ n
    ring
  have h := congrArg (fun r : Polynomial E => r.coeff (p.natDegree+m)) hid
  simp only [coeff_mul_C,coeff_map,coeff_mul_X_pow,coeff_natDegree] at h
  have h' : p.leadingCoeff.val * x = ((q * X ^ n).coeff (p.natDegree+m)).val :=
    congrArg Subtype.val h
  exact h'.symm ▸ ((q * X ^ n).coeff (p.natDegree+m)).property

variable {σ : ι → MulAut A} {τ : ι → RingAut K} {j : A →* Kˣ}
  {L : Subfield K} {V : Subgroup A}
  (he : ∀ i a, τ i (j a) = (j (σ i a) : K)) (hj : Function.Injective j)
  (hle : L ≤ constants τ)

include he hj hle in
theorem Flag.compare (hv : Flag σ V) :
    ∀ a ∈ coeff j L V, a ≠ 0 →
      ∃ b ∈ coeff j L (fixed σ), b ≠ 0 ∧
        ∀ x ∈ constants τ, a * x ∈ coeff j L V → b * x ∈ coeff j L (fixed σ) := by
  induction hv with
  | base => exact fun a ha ha₀ => ⟨a,ha,ha₀,fun _ _ h => h⟩
  | @step V W hv t ht hs hd hw ih =>
    rw [coeff_step j L hw]
    intro a ha ha₀
    have hR : coeff j L V ≤ (field j (constants τ) V).toSubring :=
      coeff_le (fun _ hx => field_const (hle hx)) (fun _ hu => field_mono hu)
    obtain ⟨c,hc,hc₀,hcx⟩ :=
      compare_one hR (hv.transcendental he hj ht hs hd) (j t).ne_zero ha ha₀
    obtain ⟨b,hb,hb₀,hbx⟩ := ih c hc hc₀
    exact ⟨b,hb,hb₀,fun x hx hax => hbx x hx (hcx x (field_const hx) hax)⟩

include he hj hle in
/-- Arbitrary field denominators reduce to Laurent denominators first. -/
theorem Flag.compare_field (hv : Flag σ V)
    (hf : ∀ a : K, ∃ b ∈ coeff j L V, ∃ c ∈ coeff j L V, c ≠ 0 ∧ a = b / c)
    (a : K) (ha : a ≠ 0) :
    ∃ b ∈ coeff j L (fixed σ), b ≠ 0 ∧
      ∀ x ∈ constants τ, a * x ∈ coeff j L V → b * x ∈ coeff j L (fixed σ) := by
  obtain ⟨u,hu,v,hv',hv₀,rfl⟩ := hf a
  have hu₀ : u ≠ 0 := by intro h; rw [h,zero_div] at ha; contradiction
  obtain ⟨b,hb,hb₀,hbx⟩ := hv.compare he hj hle u hu hu₀
  refine ⟨b,hb,hb₀,fun x hx hax => hbx x hx ?_⟩
  have h := (coeff j L V).mul_mem hv' hax
  rwa [← mul_assoc,mul_div_cancel₀ _ hv₀] at h

end K55.Laurent
