import K55.ResiduePolynomial

/-! Behavior of the two absolute values on polynomial and Laurent expressions. -/

noncomputable section
set_option autoImplicit false
namespace K55.Residue

variable {K : Type} [Field K] {R : Subring K} {t : K}
  {w u : SlopePlace K}

lemma strict_add (w : SlopePlace K) {x y : K} (h : w.v y < w.v x) :
    w.v (x+y) = w.v x := by
  apply le_antisymm ((w.ultra x y).trans (max_le le_rfl h.le))
  have hh := w.ultra (x+y) (-y)
  rw [add_neg_cancel_right, w.v.map_neg] at hh
  exact (le_max_iff.mp hh).resolve_right h.not_ge

lemma const_le (hw : ∀ a ∈ R, a ≠ 0 → w.v a = 1) (a : K) (ha : a ∈ R) : w.v a ≤ 1 := by
  by_cases e : a = 0
  · rw [e,map_zero]; exact zero_le_one
  exact (hw _ ha e).le

lemma poly_small (hw : ∀ a ∈ R, a ≠ 0 → w.v a = 1) (ht : w.v t < 1)
    (x : K) (hx : x ∈ polyRing R t) : w.v x ≤ 1 := by
  refine poly_induction (P := fun y => w.v y ≤ 1) hx (by rw [map_zero]; exact zero_le_one) ?_
  intro a ha y hy
  apply (w.ultra _ _).trans
  rw [map_mul]
  exact max_le (const_le hw _ ha) ((mul_le_of_le_one_right (w.v.nonneg _) hy).trans ht.le)

lemma poly_large (hu : ∀ a ∈ R, a ≠ 0 → u.v a = 1) (ht : 1 < u.v t)
    (x : K) (hx : x ∈ polyRing R t) (hne : x ≠ 0) :
    1 ≤ u.v x ∧ (u.v x = 1 → x ∈ R) := by
  revert hne
  refine poly_induction (P := fun y => y ≠ 0 → 1 ≤ u.v y ∧ (u.v y = 1 → y ∈ R))
    hx (fun h => (h rfl).elim) ?_
  intro a ha y hy hne
  by_cases e : y = 0
  · rw [e, mul_zero, add_zero] at hne ⊢
    exact ⟨(hu _ ha hne).ge, fun _ => ha⟩
  have hbig : 1 < u.v (t*y) := by
    rw [map_mul]
    exact ht.trans_le (le_mul_of_one_le_right (u.v.nonneg _) (hy e).1)
  rw [add_comm, strict_add u ((const_le hu _ ha).trans_lt hbig)]
  exact ⟨hbig.le, fun h => (hbig.ne' h).elim⟩

lemma poly_product (hw : ∀ a ∈ R, a ≠ 0 → w.v a = 1)
    (hu : ∀ a ∈ R, a ≠ 0 → u.v a = 1) (ht : w.v t < 1) (ht' : 1 < u.v t)
    (htw : w.v t * u.v t = 1) (x : K) (hx : x ∈ polyRing R t) (hne : x ≠ 0) :
    1 ≤ w.v x * u.v x := by
  suffices x ∈ polyRing R t ∧ (x ≠ 0 → 1 ≤ w.v x * u.v x) from this.2 hne
  refine poly_induction (P := fun y => y ∈ polyRing R t ∧ (y ≠ 0 → 1 ≤ w.v y * u.v y))
    hx ⟨(polyRing R t).zero_mem, fun h => (h rfl).elim⟩ ?_
  rintro a ha y ⟨hy,ih⟩
  have hmem := (polyRing R t).add_mem (const_mem ha)
    ((polyRing R t).mul_mem (var_mem R t) hy)
  refine ⟨hmem, fun h => ?_⟩
  by_cases e : a = 0
  · rw [e, zero_add] at h ⊢
    rw [map_mul, map_mul, mul_mul_mul_comm, htw, one_mul]
    exact ih (right_ne_zero_of_mul h)
  have hl : w.v (t*y) < w.v a := by
    rw [map_mul, hw a ha e]
    exact (mul_le_of_le_one_right (w.v.nonneg _) (poly_small hw ht y hy)).trans_lt ht
  rw [strict_add w hl, hw _ ha e, one_mul]
  exact (poly_large hu ht' _ hmem h).1

lemma laurent_product (hw : ∀ a ∈ R, a ≠ 0 → w.v a = 1)
    (hu : ∀ a ∈ R, a ≠ 0 → u.v a = 1) (ht : w.v t < 1) (ht' : 1 < u.v t)
    (htw : w.v t * u.v t = 1) (ht0 : t ≠ 0)
    (x : K) (hx : x ∈ laurentRing R t) (hne : x ≠ 0) :
    1 ≤ w.v x * u.v x := by
  obtain ⟨n,hn⟩ := clear_laurent ht0 x hx
  have h := poly_product hw hu ht ht' htw _ hn (mul_ne_zero (pow_ne_zero n ht0) hne)
  rwa [map_mul, map_mul, map_pow, map_pow, mul_mul_mul_comm, ← mul_pow, htw, one_pow,
    one_mul] at h

end K55.Residue
