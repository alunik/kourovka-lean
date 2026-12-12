import K55.ResiduePlaces
import K55.LaurentFacts

/-! Polynomial recursion in the ambient field and clearing Laurent powers. -/

noncomputable section
set_option autoImplicit false
namespace K55.Residue
open Polynomial
variable {K : Type} [Field K] {E : Subfield K} {R : Subring K} {t : K}

lemma const_mem {a : K} (ha : a ∈ R) : a ∈ polyRing R t := Subring.subset_closure (Or.inl ha)

lemma var_mem (R : Subring K) (t : K) : t ∈ polyRing R t := Subring.subset_closure (Or.inr rfl)

lemma poly_inc (R : Subring K) (t : K) : polyRing R t ≤ laurentRing R t := by
  apply Subring.closure_le.mpr
  rintro x (h|rfl)
  · exact Subring.subset_closure (Or.inl h)
  · exact Subring.subset_closure (Or.inr (Or.inl rfl))

private theorem eval_induction (R : Subring K) (t : K) {P : K → Prop} (h0 : P 0)
    (h : ∀ a ∈ R, ∀ x, P x → P (a + t*x)) (p : Polynomial R) : P (aeval t p) := by
  by_cases hp : p = 0
  · rw [hp, map_zero]; exact h0
  have ih := eval_induction R t h0 h p.divX
  rw [← p.divX_mul_X_add, map_add, map_mul, aeval_X, aeval_C, add_comm, mul_comm]
  exact h _ (p.coeff 0).property _ ih
termination_by p.degree
decreasing_by exact Polynomial.degree_divX_lt hp

theorem poly_induction {x : K} {P : K → Prop} (hx : x ∈ polyRing R t) (h0 : P 0)
    (h : ∀ a ∈ R, ∀ y, P y → P (a + t*y)) : P x := by
  have hr : Set.range (algebraMap R K) = (R : Set K) := by
    ext z
    exact ⟨by rintro ⟨y,rfl⟩; exact y.property, fun hz => ⟨⟨z,hz⟩,rfl⟩⟩
  unfold polyRing at hx
  rw [← hr, ← Algebra.adjoin_eq_ring_closure, Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p, rfl⟩ := hx
  exact eval_induction R t h0 h p

lemma split_poly (inc : R ≤ E.toSubring) (x : K) (hx : x ∈ polyRing R t) :
    ∃ r ∈ R.comap E.subtype, ∃ b ∈ polyRing R t, x = (r : K) + t*b := by
  refine poly_induction (P := fun y => ∃ r ∈ R.comap E.subtype, ∃ b ∈ polyRing R t, y = (r : K) + t*b) hx ?_ ?_
  · exact ⟨0, (R.comap E.subtype).zero_mem, 0, (polyRing R t).zero_mem, by simp⟩
  · rintro a ha y ⟨c,hc,b,hb,rfl⟩
    exact ⟨⟨a,inc ha⟩, ha, _, (polyRing R t).add_mem (const_mem (show (c : K) ∈ R from hc))
      ((polyRing R t).mul_mem (var_mem R t) hb), rfl⟩

lemma clear_laurent (ht : t ≠ 0) (x : K) (hx : x ∈ laurentRing R t) :
    ∃ n : ℕ, t ^ n * x ∈ polyRing R t := by
  let S := polyRing R t
  have ht' := var_mem R t
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx|rfl|rfl
    · exact ⟨0, by rw [pow_zero, one_mul]; exact const_mem hx⟩
    · exact ⟨0, by rw [pow_zero, one_mul]; exact ht'⟩
    · exact ⟨1, by rw [pow_one, mul_inv_cancel₀ ht]; exact S.one_mem⟩
  | zero => exact ⟨0, by rw [mul_zero]; exact S.zero_mem⟩
  | one => exact ⟨0, by rw [pow_zero, mul_one]; exact S.one_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨m+n, ?_⟩
    rw [mul_add, pow_add, mul_assoc, mul_assoc, mul_left_comm (t^m) (t^n) x]
    exact S.add_mem (S.mul_mem (S.pow_mem ht' _) hm) (S.mul_mem (S.pow_mem ht' _) hn)
  | neg x _ hx =>
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, by rw [mul_neg]; exact S.neg_mem hn⟩
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    exact ⟨m+n, by rw [pow_add, mul_mul_mul_comm]; exact S.mul_mem hm hn⟩

lemma poly_fraction (gen : Subfield.closure ((E : Set K) ∪ {t}) = ⊤)
    (frac : ∀ x ∈ E, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a/b)
    (x : K) : ∃ a ∈ polyRing R t, ∃ b ∈ polyRing R t, b ≠ 0 ∧ x = a/b := by
  apply Laurent.fractions_closure _ x (show x ∈ Subfield.closure ((E : Set K) ∪ {t}) by
    rw [gen]; exact Subfield.mem_top _)
  rintro y (hy|rfl)
  · obtain ⟨a,ha,b,hb,hb0,e⟩ := frac y hy
    exact ⟨a,const_mem ha,b,const_mem hb,hb0,e⟩
  · exact ⟨_,var_mem R y,1,(polyRing R y).one_mem,one_ne_zero,(div_one _).symm⟩

lemma poly_fractionRing (gen : Subfield.closure ((E : Set K) ∪ {t}) = ⊤)
    (frac : ∀ x ∈ E, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a/b) :
    IsFractionRing (polyRing R t) K := by
  apply IsFractionRing.of_field
  intro x
  obtain ⟨a,ha,b,hb,_,he⟩ := poly_fraction gen frac x
  exact ⟨⟨a,ha⟩,⟨b,hb⟩,he⟩

end K55.Residue
