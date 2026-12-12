import K55.SlopeBase

/-! A single finite recurrence determines the growth radius of a cyclic orbit. -/

noncomputable section
set_option autoImplicit false
namespace K55

open Finset Function Filter
variable {K E : Type*} [NormedField K] [AddCommGroup E] [Module K E]

namespace SlopeOp

/-- A first dependence yields a functional selecting its last independent vector. -/
theorem firstRelation [FiniteDimensional K E] (P : SlopeOp K E) (x : E) (hx : x ≠ 0) :
    ∃ (d : ℕ) (a : ℕ → K) (f : E →ₗ[K] K), 0 < d ∧
      (∑ i ∈ range d, a i • P^[i] x) = P^[d] x ∧
      f (P^[d-1] x) ≠ 0 ∧ ∀ i < d-1, f (P^[i] x) = 0 := by
  classical
  let u := fun i : ℕ ↦ P^[i] x
  let A : ℕ →o Submodule K E :=
    ⟨fun i ↦ Submodule.span K (u '' (↑(range i) : Set ℕ)), by
      intro i j hij
      exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (range_mono hij)))⟩
  have h : ∃ d, u d ∈ A d := by
    obtain ⟨i, hi⟩ := monotone_stabilizes_iff_noetherian.mpr
      (inferInstance : IsNoetherian K E) A
    refine ⟨i, ?_⟩
    rw [hi (i+1) (by omega)]
    exact Submodule.subset_span (Set.mem_image_of_mem u
      (show i ∈ (↑(range (i+1)) : Set ℕ) by simp))
  let d := Nat.find h
  have hd : u d ∈ A d := Nat.find_spec h
  have hd0 : 0 < d := by
    by_contra! hn
    have he : d = 0 := by omega
    rw [he] at hd
    exact hx (by simpa [u,A] using hd)
  have hlt : u (d-1) ∉ A (d-1) := Nat.find_min h (show d - 1 < d by omega)
  obtain ⟨f,hf,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hlt inferInstance
  obtain ⟨a,ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' K
    (s := range d) (v := u)).mp hd
  refine ⟨d,a,f,hd0,ha,hf,fun i hi ↦ ?_⟩
  have hu : u i ∈ A (d-1) := Submodule.subset_span
    (Set.mem_image_of_mem u (show i ∈ (↑(range (d-1)) : Set ℕ) by simpa using hi))
  have hv : f (u i) ∈ (A (d-1)).map f := ⟨u i,hu,rfl⟩
  rw [he] at hv
  exact (Submodule.mem_bot K).mp hv

lemma relation_iter (P : SlopeOp K E) {d : ℕ} {x : E} {a : ℕ → K}
    (ha : (∑ i ∈ range d, a i • P^[i] x) = P^[d] x) (k : ℕ) :
    (∑ i ∈ range d, P.σ^[k] (a i) • P^[k+i] x) = P^[k+d] x := by
  have e := congrArg (fun y ↦ P^[k] y) ha
  simpa only [P.iter_sum, P.iter_smul, iterate_add_apply] using e

lemma radius {d : ℕ} {x : E} {a : ℕ → K} (P : SlopeOp K E) (hx : x ≠ 0)
    (hd : 0 < d) (ha : (∑ i ∈ range d, a i • P^[i] x) = P^[d] x) :
    ∃ (r : ℝ) (j : ℕ), 0 < r ∧ j < d ∧
      ‖a j‖ = r^(d-j) ∧ (∀ i < d, ‖a i‖ ≤ r^(d-i)) ∧
        ∀ i < j, ‖a i‖ < r^(d-i) := by
  classical
  let b := fun i ↦ ‖a i‖ ^ (((d-i : ℕ) : ℝ)⁻¹)
  obtain ⟨l,hl,hmax⟩ := exists_max_image (range d) b (nonempty_range_iff.mpr hd.ne')
  let r := b l
  have hr0 : 0 ≤ r := Real.rpow_nonneg (norm_nonneg _) _
  have ht (i : ℕ) (hi : i < d) : ‖a i‖ ≤ r^(d-i) := by
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg (a i))
      (((d-i : ℕ) : ℝ)⁻¹)) (hmax i (mem_range.mpr hi)) (d-i)
    simpa only [b, Real.rpow_inv_natCast_pow (norm_nonneg (a i)) (show d-i ≠ 0 by omega)]
      using hpow
  have hr : 0 < r := by
    by_contra! h
    have he : r = 0 := le_antisymm h hr0
    have hz (i : ℕ) (hi : i ∈ range d) : a i = 0 := by
      have hdi := mem_range.mp hi
      have hb := ht i hdi
      rw [he, zero_pow (show d-i ≠ 0 by omega)] at hb
      exact norm_le_zero_iff.mp hb
    have heq : P^[d] x = 0 := by
      rw [← ha]
      exact sum_eq_zero fun i hi ↦ by rw [hz i hi, zero_smul]
    exact hx ((P.toAddEquiv.injective.iterate d) (heq.trans (P.iter_zero d).symm))
  have hex : ∃ i : ℕ, i < d ∧ ‖a i‖ = r^(d-i) := by
    have hlt := mem_range.mp hl
    exact ⟨l, hlt, (Real.rpow_inv_natCast_pow (norm_nonneg (a l))
      (show d-l ≠ 0 by omega)).symm⟩
  obtain ⟨hj,he⟩ := Nat.find_spec hex
  refine ⟨r, Nat.find hex, hr, hj, he, ht, fun i hi ↦ ?_⟩
  exact lt_of_le_of_ne (ht i (hi.trans hj)) fun e ↦
    Nat.find_min hex hi ⟨hi.trans hj, e⟩


private lemma ultraSum (p : E → ℝ) (h0 : p 0 = 0)
    (hp : ∀ u v, p (u+v) ≤ max (p u) (p v))
    {b : ℝ} (hb : 0 ≤ b) {s : Finset ℕ} {f : ℕ → E}
    (h : ∀ i ∈ s, p (f i) ≤ b) : p (∑ i ∈ s, f i) ≤ b := by
  induction s using Finset.induction_on with
  | empty => rwa [sum_empty, h0]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (hp _ _).trans (max_le (h i (mem_insert_self ..))
      (ih fun j hj ↦ h j (mem_insert_of_mem hj)))

private lemma ultraSumLt (p : E → ℝ) (h0 : p 0 = 0)
    (hp : ∀ u v, p (u+v) ≤ max (p u) (p v))
    {b : ℝ} (hb : 0 < b) {s : Finset ℕ} {f : ℕ → E}
    (h : ∀ i ∈ s, p (f i) < b) : p (∑ i ∈ s, f i) < b := by
  induction s using Finset.induction_on with
  | empty => rwa [sum_empty, h0]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (hp _ _).trans_lt (max_lt (h i (mem_insert_self ..))
      (ih fun j hj ↦ h j (mem_insert_of_mem hj)))

lemma orbitUpper (P : SlopeOp K E) {d : ℕ} {x : E} {a : ℕ → K}
    (ha : (∑ i ∈ range d, a i • P^[i] x) = P^[d] x)
    {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hA : ∀ i < d, ‖a i‖ ≤ r^(d-i))
    (p : E → ℝ) (h0 : p 0 = 0) (hp : ∀ u v, p (u+v) ≤ max (p u) (p v))
    (hs : ∀ (a : K) u, p (a • u) = ‖a‖ * p u)
    (hu : ∀ i < d, p (P^[i] x) ≤ C * r^i) :
    ∀ n, p (P^[n] x) ≤ C * r^n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < d
    · exact hu n hn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + d := ⟨n-d,by omega⟩
    rw [← P.relation_iter ha k]
    apply ultraSum p h0 hp (by positivity)
    intro i hi
    have h := mem_range.mp hi
    rw [hs,P.iter_σ_norm]
    calc
      _ ≤ ‖a i‖ * (C * r^(k+i)) :=
        mul_le_mul_of_nonneg_left (ih (k+i) (by omega)) (norm_nonneg _)
      _ ≤ r^(d-i) * (C * r^(k+i)) :=
        mul_le_mul_of_nonneg_right (hA i h) (by positivity)
      _ = C * r^(k+d) := by
        rw [mul_left_comm, ← pow_add, show d-i+(k+i) = k+d by omega]

lemma orbitLower (P : SlopeOp K E) {d j : ℕ} {x : E} {a : ℕ → K}
    (ha : (∑ i ∈ range d, a i • P^[i] x) = P^[d] x)
    {r C : ℝ} (hr : 0 < r) (hC : 0 < C)
    (hA : ∀ i < d, ‖a i‖ ≤ r^(d-i)) (hj : j < d)
    (haj : ‖a j‖ = r^(d-j)) (hlt : ∀ i < j, ‖a i‖ < r^(d-i))
    (p : E → ℝ) (h0 : p 0 = 0) (hp : ∀ u v, p (u+v) ≤ max (p u) (p v))
    (hs : ∀ (a : K) u, p (a • u) = ‖a‖ * p u)
    (hnn : ∀ v, 0 ≤ p v) (hu : ∀ n, p (P^[n] x) ≤ C * r^n)
    (hl : C * r^(d-1) ≤ p (P^[d-1] x)) :
    ∃ᶠ n in atTop, C * r^n ≤ p (P^[n] x) := by
  classical
  intro he
  have ht : ∃ n : ℕ, ∀ t ≥ n, p (P^[t] x) < C * r^t :=
    eventually_atTop.1 (he.mono fun _ h ↦ lt_of_not_ge h)
  let N := Nat.find ht
  have hN : ∀ t ≥ N, p (P^[t] x) < C * r^t := Nat.find_spec ht
  have hd : d-1 < N := lt_of_not_ge fun h ↦ (hN (d-1) h).not_ge hl
  obtain ⟨k, hk⟩ : ∃ k : ℕ, N = k + j + 1 := ⟨N-j-1,by omega⟩
  have hpeak : C * r^(k+j) ≤ p (P^[k+j] x) := by
    by_contra! hc
    apply Nat.find_min ht (show k+j < N by omega)
    intro t h
    rcases h.eq_or_lt with h'|h'
    · exact h' ▸ hc
    · exact hN t (by omega)
  let g : ℕ → E := fun i ↦ P.σ^[k] (a i) • P^[k+i] x
  have hsum : (∑ i ∈ range d, g i) = P^[k+d] x := P.relation_iter ha k
  have hscale (i : ℕ) (hi : i < d) : r^(d-i) * (C * r^(k+i)) = C * r^(k+d) := by
    rw [mul_left_comm, ← pow_add, show d-i+(k+i) = k+d by omega]
  have heq (i : ℕ) : p (g i) = ‖a i‖ * p (P^[k+i] x) := by
    unfold g
    rw [hs,P.iter_σ_norm]
  have hgj : C * r^(k+d) ≤ p (g j) := by
    rw [heq, haj, ← hscale j hj]
    exact mul_le_mul_of_nonneg_left hpeak (by positivity)
  have hrest : p (∑ i ∈ (range d).erase j, g i) < C * r^(k+d) := by
    apply ultraSumLt p h0 hp (by positivity)
    intro i hi
    obtain ⟨hne,hdi⟩ := mem_erase.mp hi
    have h := mem_range.mp hdi
    rw [heq, ← hscale i h]
    rcases lt_or_gt_of_ne hne with h1|h1
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hu _) (norm_nonneg _))
        (mul_lt_mul_of_pos_right (hlt i h1) (by positivity))
    · exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (hA i h) (hnn _))
        (mul_lt_mul_of_pos_left (hN _ (by omega)) (by positivity))
  have hj' : j ∈ range d := mem_range.mpr hj
  have he : g j = P^[k+d] x + (-1 : K) • (∑ i ∈ (range d).erase j, g i) := by
    rw [sum_erase_eq_sub hj', hsum, neg_one_smul]
    abel
  apply hgj.not_gt
  rw [he]
  refine (hp _ _).trans_lt (max_lt (hN _ (by omega)) ?_)
  rw [hs, norm_neg, norm_one, one_mul]
  exact hrest

end SlopeOp

end K55
