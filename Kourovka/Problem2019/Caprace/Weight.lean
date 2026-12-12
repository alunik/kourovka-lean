import Caprace.Penalty

/-!
# Weights for the excursion sum

The chain penalty cancels the prefactor of the conditional survival bound.
Weights multiply over disjoint lists of children, and a local update changes
only the penalty of the continued chain. The deterministic estimate ensures
that every retained failure has weight at least one for large enough d.
-/

noncomputable section
namespace Caprace

open scoped BigOperators Classical
open Filter Finset

/-- Weight with N horizontal steps, E excursion vertices, and total charge P. -/
def excursionWeight (A : ℝ) (N E : ℕ) (P : ℝ) : ℝ :=
  Real.exp (-A * ((N : ℝ) - 4 * E) - P)

theorem penalty_nonneg {L γ : ℝ} (hL : 0 ≤ L) (hγ : 0 < γ) (hγ' : γ ≤ 1) (h : ℕ) :
    0 ≤ penalty L γ h := by
  have hl : 0 ≤ Real.log (1 / γ) :=
    Real.log_nonneg ((le_div_iff₀ hγ).2 (by simpa using hγ'))
  exact le_min hL (by positivity)

theorem penalty_zero {L : ℝ} (hL : 0 ≤ L) (γ : ℝ) : penalty L γ 0 = 0 := by
  simp [penalty, min_eq_right hL]

theorem penalty_mono {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (L : ℝ) {h k : ℕ} (hh : h ≤ k) : penalty L γ h ≤ penalty L γ k := by
  have hl : 0 ≤ Real.log (1 / γ) :=
    Real.log_nonneg ((le_div_iff₀ hγ).2 (by simpa using hγ'))
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) hl)

/-- Exact cancellation in the conditional continuation estimate. -/
theorem penalty_absorb (L : ℝ) {γ : ℝ} (hγ : 0 < γ) (h : ℕ) :
    Real.exp (-penalty L γ h) * min 1 (Real.exp L * γ^h) = γ^h := by
  let a := (h : ℝ) * Real.log (1/γ)
  have ha : Real.exp (-a) = γ^h := by
    rw [show -a = (h : ℝ) * Real.log γ by
          dsimp [a]
          rw [one_div, Real.log_inv]
          ring,
        Real.exp_nat_mul, Real.exp_log hγ]
  have he : Real.exp L * γ^h = Real.exp (L-a) := by
    rw [← ha, ← Real.exp_add, sub_eq_add_neg]
  change Real.exp (-min L a) * min 1 (Real.exp L * γ^h) = γ^h
  rw [he]
  rcases le_total L a with hla | hal
  · have hle : Real.exp (L-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [min_eq_left hla, min_eq_right hle, ← Real.exp_add,
      show -L + (L-a) = -a by ring, ha]
  · have hge : 1 ≤ Real.exp (L-a) := Real.one_le_exp_iff.mpr (by linarith)
    rw [min_eq_right hal, min_eq_left hge, mul_one, ha]

theorem excursionWeight_pos (A : ℝ) (N E : ℕ) (P : ℝ) :
    0 < excursionWeight A N E P := Real.exp_pos _

@[simp] theorem excursionWeight_zero (A : ℝ) : excursionWeight A 0 0 0 = 1 := by
  simp [excursionWeight]

theorem excursionWeight_add (A : ℝ) (N M E F : ℕ) (P Q : ℝ) :
    excursionWeight A (N+M) (E+F) (P+Q) =
      excursionWeight A N E P * excursionWeight A M F Q := by
  unfold excursionWeight
  rw [← Real.exp_add]
  push_cast
  congr 1
  ring

theorem excursionWeight_sum {ι : Type*} (A : ℝ) (T : Finset ι)
    (N E : ι → ℕ) (P : ι → ℝ) :
    excursionWeight A (∑ i ∈ T, N i) (∑ i ∈ T, E i) (∑ i ∈ T, P i) =
      ∏ i ∈ T, excursionWeight A (N i) (E i) (P i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi,
      Finset.prod_insert hi, excursionWeight_add, ih]

/-- Local factor of a seed, with the child weights already accumulated. -/
theorem excursionWeight_seed (A : ℝ) (N E direct : ℕ) (P : ℝ) :
    excursionWeight A (N+direct) (E+1) P =
      Real.exp (4*A) * Real.exp (-A)^direct * excursionWeight A N E P := by
  unfold excursionWeight
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  push_cast
  congr 1
  ring

theorem excursionWeight_add_charge (A : ℝ) (N E : ℕ) (P Q : ℝ) :
    excursionWeight A N E (P+Q) = excursionWeight A N E P * Real.exp (-Q) := by
  unfold excursionWeight
  rw [← Real.exp_add]
  congr 1
  ring

/-- Extend a chain by one parent, including all other children and direct
horizontal steps at that parent. Here P excludes the penalty of the chain
being extended and Q is the sum of the penalties in the side children. -/
theorem excursionWeight_continue (A L γ : ℝ) (N M E F direct h : ℕ) (P Q : ℝ) :
    excursionWeight A (N+M+direct) (E+F+1) (P+Q+penalty L γ (h+1)) =
      Real.exp (4*A) * Real.exp (-A)^direct *
        (excursionWeight A N E (P+penalty L γ h) * excursionWeight A M F Q) *
        Real.exp (penalty L γ h - penalty L γ (h+1)) := by
  unfold excursionWeight
  rw [← Real.exp_nat_mul]
  repeat rw [← Real.exp_add]
  push_cast
  congr 1
  ring

/-- The charge at the top of an h-step continuation removes its prefactor. -/
theorem excursionWeight_absorb (A L : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (N E h : ℕ) (P : ℝ) :
    excursionWeight A N E (P + penalty L γ h) * min 1 (Real.exp L * γ^h) =
      excursionWeight A N E P * γ^h := by
  rw [excursionWeight_add_charge, mul_assoc, penalty_absorb L hγ h]

theorem failure_weight_ge_one {A P : ℝ} {N E : ℕ} (hA : 0 ≤ A)
    (hfail : N ≤ 2*E) (hcost : P ≤ (N : ℝ)*A) :
    1 ≤ excursionWeight A N E P := by
  have hfail' : (N : ℝ) ≤ 2*E := by exact_mod_cast hfail
  apply Real.one_le_exp_iff.mpr
  nlinarith [mul_le_mul_of_nonneg_left hfail' hA]

/-- Every failure carrying a valid seed layout receives weight at least one.
The same threshold works for every number of vertices and all γ and h. -/
theorem eventually_failure_weight_ge_one (C A : ℝ) (hC : 0 ≤ C) (hA : 0 < A) :
    ∀ᶠ d : ℕ in atTop, ∀ {α ι : Type*} {U : Finset α} {T : Finset ι}
      {S : ι → Finset α} {j : ι → ℕ}, SeedLayout d U T S j →
      ∀ (γ : ℝ) (h : ι → ℕ) (E : ℕ), U.card ≤ 2*E →
      1 ≤ excursionWeight A U.card E
        (∑ i ∈ T, penalty (seedCap C d (S i).card) γ (h i)) := by
  filter_upwards [eventually_sum_penalty C A hC hA] with d hd
  intro α ι U T S j hl γ h E hfail
  exact failure_weight_ge_one hA.le hfail (hd hl γ h)

end Caprace

