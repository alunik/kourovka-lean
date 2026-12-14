import K20111.Order

noncomputable section
open MvPowerSeries Finsupp
namespace K20111

variable {n d e : ℕ} {f : R}

theorem O.coeff_zero (hf : O n f) {a : Bool →₀ ℕ} (ha : a.degree < n) :
    coeff a f = 0 :=
  coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr ha) hf)

theorem O.monoTerm (a : Bool →₀ ℕ) (c : k) : O a.degree (monomial a c) := by
  by_cases h : c = 0
  · simp [h, O]
  · exact le_of_eq (order_monomial_of_ne_zero h).symm

theorem O.induction {P : ℕ → R → Prop} {n : ℕ} {f : R} (h : O n f) (b : ℕ)
    (hadd : ∀ {d : ℕ} {f g : R}, P d f → P d g → P d (f+g))
    (hc : ∀ c : k, P 0 (C c))
    (hx : ∀ {d : ℕ} {f : R}, O d f → P d f → ∀ i, P (d+1) (f * MvPowerSeries.X i))
    (hl : ∀ {d : ℕ} {f : R}, O (d+1) f → P (d+1) f → P d f)
    (ht : ∀ {d : ℕ} {f : R}, O d f → O b f → P d f) : P n f := by
  classical
  have term (a : Bool →₀ ℕ) (c : k) : P a.degree (monomial a c) := by
    induction a using Finsupp.induction₂ with
    | zero => simpa using hc c
    | add_single i t a _ hne ih =>
      clear hne
      induction t with
      | zero => simpa using ih
      | succ t it =>
        have H := hx (O.monoTerm _ _) it i
        rw [X_def, monomial_mul_monomial, mul_one, add_assoc, ← single_add] at H
        simpa only [map_add, degree_single, Nat.add_assoc] using H
  have down {j : ℕ} {g : R} (hj : n ≤ j) (ho : O j g) (p : P j g) : P n g := by
    induction hj with
    | refl => exact p
    | @step t _ ih => exact ih (ho.mono (Nat.le_succ _)) (hl ho p)
  let s := (Finsupp.finite_of_degree_lt (σ := Bool) b).toFinset
  let M := fun a : Bool →₀ ℕ => (monomial a (coeff a f) : R)
  have good (a : Bool →₀ ℕ) : O n (M a) ∧ P n (M a) := by
    by_cases ha : n ≤ a.degree
    · exact ⟨(O.monoTerm _ _).mono ha, down ha (O.monoTerm _ _) (term _ _)⟩
    · have hz : M a = 0 := by simp [M, h.coeff_zero (lt_of_not_ge ha)]
      rw [hz]; exact ⟨O.zero _, ht (O.zero _) (O.zero _)⟩
  have sum (t : Finset (Bool →₀ ℕ)) : O n (∑ a ∈ t, M a) ∧ P n (∑ a ∈ t, M a) := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact ⟨O.zero _, ht (O.zero _) (O.zero _)⟩
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact ⟨(good a).1.add ih.1, hadd (good a).2 ih.2⟩
  have rem : O b (f - ∑ a ∈ s, M a) := by
    apply nat_le_order
    intro a ha
    rw [map_sub, map_sum, Finset.sum_eq_single_of_mem a (by simpa [s] using ha)]
    · simp [M]
    · intro j _ hne; simp [M, coeff_monomial, Ne.symm hne]
  simpa using hadd (ht (h.sub (sum s).1) rem) (sum s).2

theorem O.subst_diff {u v : V} (hf : O d f) (hu : Deep 1 u) (hv : Deep 1 v)
    (h : Deep e (u-v)) (he : 1 ≤ e) :
    O (d+e-1) (MvPowerSeries.subst u f - MvPowerSeries.subst v f) := by
  refine hf.induction (P := fun j a => O (min (d+e-1) (j+e-1)) (MvPowerSeries.subst u a - MvPowerSeries.subst v a))
    (d+e-1) ?_ ?_ ?_ ?_ ?_ |>.mono (by omega)
  · intro j a b ha hb
    rw [subst_add hu.hs, subst_add hv.hs, add_sub_add_comm]
    exact ha.add hb
  · intro c; rw [subst_C, subst_C, sub_self]; exact O.zero _
  · intro j a ho ha i
    rw [subst_mul hu.hs, subst_mul hv.hs, subst_X hu.hs, subst_X hv.hs,
        show MvPowerSeries.subst u a * u i - MvPowerSeries.subst v a * v i =
          (MvPowerSeries.subst u a - MvPowerSeries.subst v a) * u i + MvPowerSeries.subst v a * (u i - v i) by ring]
    exact ((ha.mul (hu i)).mono (by omega)).add (((ho.subst hv).mul (h i)).mono (by omega))
  · intro j a _ ha
    exact ha.mono (by omega)
  · intro j a _ ha; exact ((ha.subst hu).sub (ha.subst hv)).mono (min_le_left _ _)
end K20111
