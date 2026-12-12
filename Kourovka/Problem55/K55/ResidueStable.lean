import K55.ResidueValuation

/-! The two places are invariant under triangular change of variables. -/

noncomputable section
set_option autoImplicit false
namespace K55.Residue

variable {K : Type} [Field K] {R : Subring K} {t : K}
  {w : SlopePlace K} {E : Subfield K} {α : K ≃+* K} {σ : E ≃+* E}

lemma stable_poly (hw : ∀ a ∈ R, a ≠ 0 → w.v a = 1) (ht : w.v t ≠ 1)
    (hc : ∀ a ∈ R, w.v (α a) = w.v a) (hα : w.v (α t) = w.v t)
    (x : K) (hx : x ∈ polyRing R t) : w.v (α x) = w.v x := by
  suffices x ∈ polyRing R t ∧ w.v (α x) = w.v x from this.2
  refine poly_induction (P := fun y => y ∈ polyRing R t ∧ w.v (α y) = w.v y)
    hx ⟨(polyRing R t).zero_mem, by rw [map_zero]⟩ ?_
  rintro a ha y ⟨hy,ih⟩
  refine ⟨(polyRing R t).add_mem (const_mem ha) ((polyRing R t).mul_mem (var_mem R t) hy), ?_⟩
  have hm : w.v (α (t*y)) = w.v (t*y) := by rw [map_mul, map_mul, map_mul, hα, ih]
  by_cases ea : a = 0
  · rw [ea,zero_add]; exact hm
  by_cases ey : y = 0
  · rw [ey,mul_zero,add_zero]; exact hc a ha
  rw [map_add]
  rcases ht.lt_or_gt with h|h
  · have h₁ : w.v (t*y) < w.v a := by
      rw [map_mul, hw _ ha ea]
      exact (mul_le_of_le_one_right (w.v.nonneg _) (poly_small hw h y hy)).trans_lt h
    have h₂ : w.v (α (t*y)) < w.v (α a) := by rwa [hm,hc _ ha]
    rw [strict_add w h₁, strict_add w h₂, hc _ ha]
  · have h₁ : w.v a < w.v (t*y) := by
      rw [map_mul, hw _ ha ea]
      exact h.trans_le (le_mul_of_one_le_right (w.v.nonneg _) (poly_large hw h y hy ey).1)
    have h₂ : w.v (α a) < w.v (α (t*y)) := by rwa [hm,hc _ ha]
    rw [add_comm a, add_comm (α a), strict_add w h₁, strict_add w h₂, hm]

lemma stable_place (inc : R ≤ E.toSubring)
    (frac : ∀ x ∈ E, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a/b)
    (gen : Subfield.closure ((E : Set K) ∪ {t}) = ⊤)
    (hw : ∀ a ∈ E, a ≠ 0 → w.v a = 1) (ht : w.v t ≠ 1)
    (h0 : t ≠ 0) (res : ∀ x : E, α (x:K) = (σ x:K))
    (fac : ∃ a ∈ R, a⁻¹ ∈ R ∧ α t = a * t)
    (x : K) : w.v (α x) = w.v x := by
  obtain ⟨a,ha,_,ea⟩ := fac
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (ea ▸ (map_ne_zero α).mpr h0)
  have hα : w.v (α t) = w.v t := by rw [ea, map_mul, hw _ (inc ha) ha0, one_mul]
  have hc : ∀ a ∈ R, w.v (α a) = w.v a := by
    intro b hb
    by_cases hb' : b = 0
    · rw [hb',map_zero]
    have h' : α b ∈ E := by rw [res ⟨b,inc hb⟩]; exact (σ _).property
    rw [hw _ (inc hb) hb', hw _ h' ((map_ne_zero α).mpr hb')]
  obtain ⟨b,hb,d,hd,_,rfl⟩ := poly_fraction gen frac x
  have he := stable_poly (R := R) (fun a h => hw a (inc h)) ht hc hα
  rw [map_div₀,map_div₀,map_div₀,he b hb,he d hd]

end K55.Residue
