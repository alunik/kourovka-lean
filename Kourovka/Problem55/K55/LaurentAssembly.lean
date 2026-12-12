import K55.LaurentCompare
import K55.TowerMap

/-! Descent to the fixed field of a central automorphism. -/

noncomputable section
namespace K55.Laurent

variable {A ι K : Type} [CommGroup A] [Group.FG A] [Field K]

theorem coefficient_tower
    (j : A →* Kˣ) (hj : Function.Injective j)
    (Z : Unit → MulAut A) (T : ι → MulAut A)
    (ζ : Unit → RingAut K) (τ : ι → RingAut K)
    (F : Subfield K) (τF : ι → RingAut F)
    (hF : F = constants ζ)
    (hZ : ∀ i a, ζ i (j a) = (j (Z i a) : K))
    (hT : ∀ i a, τ i (j a) = (j (T i a) : K))
    (he : ∀ i x, (τF i x).val = τ i x.val)
    (hle : ∀ x : K, (∀ i, τ i x = x) → x ∈ F)
    (hz : (fixed Z).PowSaturated) (ht : (fixed T).PowSaturated)
    (hzt : fixed T ≤ fixed Z)
    (hst : ∀ i, ∀ a ∈ fixed Z, T i a ∈ fixed Z)
    (hdz : ∃ d : ℕ, ∀ a, diff Z IsOfFinOrder d a)
    (hdt : ∃ d : ℕ, ∀ a, diff T IsOfFinOrder d a)
    (hfrac : ∀ S : Subring K, (∀ a : ℚ, (a : K) ∈ S) → (∀ a, (j a : K) ∈ S) →
      ∀ x : K, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b) :
    ∃ (S : Subring K) (R : Subring F),
      (∀ a : ℚ, (a : K) ∈ S) ∧ (∀ a, (j a : K) ∈ S) ∧
      IsNoetherianRing R ∧ Tower τF ⊤ R ∧
      (∀ a : K, a ≠ 0 → ∃ b : F, b ≠ 0 ∧ ∀ x : F, a * (x : K) ∈ S → b * x ∈ R) := by
  let L := constants τ
  let S := coeff j L ⊤
  let R := coeff j L (fixed Z)
  let E := field j L (fixed Z)
  have hL : L ≤ F := fun x hx => hle x hx
  have hL' : L ≤ constants ζ := hF ▸ hL
  have hQ (a : ℚ) : (a : K) ∈ S := coeff_const (show (a : K) ∈ L from
    mem_constants.mpr fun _ => map_ratCast _ _)
  have hU (u : A) : (j u : K) ∈ S := coeff_mono (Subgroup.mem_top _)
  obtain ⟨d,hd⟩ := hdz
  obtain ⟨e,he'⟩ := hdt
  have hfZ : Flag Z ⊤ := flag_of_diff hz (fun _ _ _ => Or.inr (Subgroup.mem_top _))
    le_top (fun _ _ _ => Subgroup.mem_top _) (fun a _ => hd a)
  have hfT : Flag T (fixed Z) := flag_of_diff ht hz hzt hst (fun a _ => he' a)
  have tower : Tower τ E R := hfT.tower hT hj
  have hcmp (a : K) (ha : a ≠ 0) :
      ∃ b ∈ R, b ≠ 0 ∧ ∀ x ∈ F, a * x ∈ S → b * x ∈ R := by
    rw [hF]
    exact hfZ.compare_field hZ hj hL' (hfrac S hQ hU) a ha
  have hEF : E ≤ F := field_le (fun _ h => hL h) (fun u hu => by
    rw [hF]; exact base_fixed hZ u hu)
  have hFE : F ≤ E := by
    intro x hx
    obtain ⟨u,hu,v,_,hv,rfl⟩ := hfrac S hQ hU x
    obtain ⟨b,hb,hb₀,hbx⟩ := hcmp v hv
    have h := E.div_mem (tower.inc (hbx _ hx (by rwa [mul_div_cancel₀ _ hv]))) (tower.inc hb)
    rwa [mul_div_cancel_left₀ _ hb₀] at h
  have htop : E.comap F.subtype = ⊤ :=
    top_unique (fun x _ => hFE x.property)
  have tower' : Tower τF ⊤ (R.comap F.subtype) := by
    rw [← htop]
    exact tower.pull F.subtype τF he (fun _ hx => ⟨⟨_,hEF hx⟩,rfl⟩)
  refine ⟨S,R.comap F.subtype,hQ,hU,tower'.noetherian,tower',?_⟩
  intro a ha
  obtain ⟨b,hb,hb₀,hbx⟩ := hcmp a ha
  exact ⟨⟨b,hEF (tower.inc hb)⟩,fun h => hb₀ (congrArg Subtype.val h),
    fun x h => hbx x x.property h⟩

end K55.Laurent
