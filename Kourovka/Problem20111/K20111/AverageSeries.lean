import K20111.AverageShear

/-! Apply the finite identity to arbitrary series via finite truncations. -/

noncomputable section
namespace K20111.Average
open MvPowerSeries Finset
variable {i : Bool} {m l d L : ℕ} {f : R}

def term (i : Bool) (c : k) (a b : ℕ) : R := C c * X i ^ a * X (!i) ^ b

lemma term_mul (i : Bool) (c e : k) (a b a' b' : ℕ) :
    term i c a b * term i e a' b' = term i (c*e) (a+a') (b+b') := by
  simp only [term, map_mul, pow_add]; ring

lemma term_ord (i : Bool) (c : k) (a b : ℕ) : O (a+b) (term i c a b) :=
  ((ox i a).mul_left _).mul (ox _ b)

lemma avg_term (i : Bool) (hm : 2 ≤ m) (l : ℕ) (c : k) (a b : ℕ) :
    avg i hm l (term i c a b) =
      C c * X i ^ a * ∑ u : Idx l, node i m u ^ b := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  have h := (shear i hm u).hasSubst
  rw [term, subst_mul h, subst_mul h, subst_C, subst_pow h, subst_pow h,
    subst_X h, subst_X h, shear_i, shear_j]

abbrev Exp := Bool →₀ ℕ

lemma mono_term (i : Bool) (e : Exp) (c : k) :
    monomial e c = term i c (e i) (e (!i)) := by
  rw [monomial_eq', Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_bool]
  cases i <;> simp only [term, Bool.not_true, Bool.not_false] <;> ring

lemma deg (i : Bool) (e : Exp) : e.degree = e i + e (!i) := by
  rw [Finsupp.degree_eq_sum, Fintype.sum_bool]
  cases i <;> simp [add_comm]

def terms (d : ℕ) (f : R) : Finset Exp :=
  ((Finsupp.finite_of_degree_lt (σ := Bool) d).toFinset).filter fun e => coeff e f ≠ 0

lemma mem_terms {e : Exp} :
    e ∈ terms d f ↔ e.degree < d ∧ coeff e f ≠ 0 := by simp [terms]

def part (d : ℕ) (f : R) : R :=
  ∑ e ∈ terms d f, monomial e (coeff e f)

lemma rem_ord (d : ℕ) (f : R) : O d (f - part d f) := by
  apply nat_le_order
  intro e he
  rw [map_sub, part, map_sum]
  by_cases h : coeff e f = 0
  · rw [h, Finset.sum_eq_zero, sub_zero]
    intro e' he'
    have hne : e ≠ e' := by rintro rfl; exact (mem_terms.mp he').2 h
    exact coeff_monomial_ne hne _
  rw [Finset.sum_eq_single_of_mem e (mem_terms.mpr ⟨he, h⟩), coeff_monomial_same, sub_self]
  intro a _ hne
  exact coeff_monomial_ne hne.symm _

lemma avg_ord (i : Bool) (hm : 2 ≤ m) (hd : O L (disc i m l)) (hf : O d f) :
    O (L + (d+1-Fintype.card (Idx l))) (avg i hm l f) := by
  let N := L + (d+1-Fintype.card (Idx l))
  have h₁ : O N (avg i hm l (f - part N f)) :=
    osum (fun u _ => (rem_ord N f).subst (shear i hm u).deep)
  have h₂ : O N (avg i hm l (part N f)) := by
    rw [part, map_sum]
    apply osum
    intro e he
    have hle : d ≤ e.degree :=
      le_of_not_gt fun h => (mem_terms.mp he).2 (kill hf h)
    rw [mono_term i, avg_term]
    rw [deg i e] at hle
    exact (((ox i (e i)).mul_left _).mul (trace_bound i hm hd _)).mono (by
      unfold N; omega)
  rw [map_sub] at h₁
  simpa only [sub_add_cancel] using h₁.add h₂

end K20111.Average
