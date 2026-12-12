import K55.ResidueValuation

/-! A Laurent unit of order zero comes from the lower Laurent ring. -/

noncomputable section
set_option autoImplicit false
namespace K55.Residue
variable {K : Type} [Field K] {E : Subfield K} {R : Subring K} {t : K}
  {w u : SlopePlace K}

lemma poly_divide (inc : R ≤ E.toSubring) (hw : ∀ a ∈ R, a ≠ 0 → w.v a = 1)
    (ht : w.v t < 1) (x : K) (hx : x ∈ polyRing R t) (h : w.v x < 1) :
    ∃ b ∈ polyRing R t, x = t*b := by
  obtain ⟨a,ha,b,hb,rfl⟩ := split_poly inc x hx
  by_cases e : (a:K) = 0
  · exact ⟨b,hb,by rw [e, zero_add]⟩
  have hl : w.v (t*b) < w.v (a:K) := by
    rw [map_mul, hw (a : K) ha e]
    exact (mul_le_of_le_one_right (w.v.nonneg _) (poly_small hw ht b hb)).trans_lt ht
  rw [strict_add w hl, hw (a : K) ha e] at h
  exact absurd h (lt_irrefl _)

lemma lower_unit (inc : R ≤ E.toSubring) (hw : ∀ a ∈ R, a ≠ 0 → w.v a = 1)
    (hu : ∀ a ∈ R, a ≠ 0 → u.v a = 1) (ht : w.v t < 1) (ht' : 1 < u.v t)
    (ht0 : t ≠ 0) (x : K) (hx : x ∈ laurentRing R t) (hxi : x⁻¹ ∈ laurentRing R t)
    (h : w.v x = 1) : ∃ y ∈ R.comap E.subtype, y⁻¹ ∈ R.comap E.subtype ∧ (y : K) = x := by
  let D : Step K := {
    S := polyRing R t
    T := laurentRing R t
    t := t
    v := w.v
    inc := poly_inc _ _
    t_mem := var_mem _ _
    inv_mem := Subring.subset_closure (Or.inr (Or.inr rfl))
    t_pos := w.v.pos_iff.mpr ht0
    t_lt := ht
    integral := poly_small hw ht
    divide := poly_divide inc hw ht
    clear := clear_laurent ht0 }
  have hx0 : x ≠ 0 := w.v.pos_iff.mp (h.symm ▸ zero_lt_one)
  have hi : w.v x⁻¹ = 1 := by rw [map_inv₀,h,inv_one]
  obtain ⟨l,hx'⟩ := poly_large hu ht' x (D.no_pole hx h.le) hx0
  obtain ⟨l',hxi'⟩ := poly_large hu ht' _ (D.no_pole hxi hi.le) (inv_ne_zero hx0)
  rw [map_inv₀, one_le_inv₀ (u.v.pos_iff.mpr hx0)] at l'
  have e : u.v x = 1 := l'.antisymm l
  exact ⟨⟨_, inc (hx' e)⟩, hx' e, hxi' (by rw [map_inv₀,e,inv_one]), rfl⟩

end K55.Residue
