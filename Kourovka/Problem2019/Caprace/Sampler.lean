import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
An elementary finite form of predictable sampling. The observation at a
level can be the entire already exposed part of the forest. The payoff
can depend on the whole forest, including an indicator of future regularity.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace Caprace.Sampling

variable {I A B Ω : Type*} [Fintype I] [Fintype A] [Fintype B] [Fintype Ω]

def policyMass (p : B → A → ℝ) (f : B → A) : ℝ := ∏ t, p t (f t)

theorem policyTotal {p : B → A → ℝ} (ht : ∀ b, ∑ a, p b a = 1) :
    ∑ f, policyMass p f = 1 := by
  unfold policyMass
  rw [← Fintype.prod_sum]
  simp [ht]

theorem policyValue {p : B → A → ℝ} (ht : ∀ b, ∑ a, p b a = 1) (b : B) (a : A) :
    ∑ f : B → A, (if f b = a then policyMass p f else 0) = p b a := by
  let q : B → A → ℝ := fun t u => if t = b then (if u = a then p t u else 0) else p t u
  have he (f : B → A) :
      (if f b = a then policyMass p f else 0) = ∏ t, q t (f t) := by
    by_cases h : f b = a
    · rw [ite_eq_left h]
      apply prod_congr rfl
      intro t _
      by_cases ht' : t = b
      · subst t; simp [q, h]
      · simp [q, ht']
    · rw [ite_eq_right h]
      exact (prod_eq_zero (mem_univ b) (by simp [q, h])).symm
  simp_rw [he]
  rw [← Fintype.prod_sum, prod_eq_single b]
  · simp [q]
  · intro t _ htb
    simpa [q, htb] using ht t
  · simp

def mass (p : I → B → A → ℝ) (π : I → B → A) : ℝ :=
  ∏ i, policyMass (p i) (π i)

variable [DecidableEq I]

theorem runMass {p : I → B → A → ℝ} (ht : ∀ i b, ∑ a, p i b a = 1)
    (o : I → B) (x : I → A) :
    (∏ i, p i (o i) (x i)) =
      ∑ π : I → B → A, if (fun i => π i (o i)) = x then mass p π else 0 := by
  have he (i : I) := (policyValue (ht i) (o i) (x i)).symm
  conv_lhs => arg 2; ext i; rw [he i]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro π _
  split_ifs with h
  · unfold mass
    apply prod_congr rfl
    intro i _
    exact ite_eq_left (congrFun h i)
  · have h' : ∃ i, π i (o i) ≠ x i := by
      by_contra! h'
      exact h (funext h')
    obtain ⟨i, hi⟩ := h'
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem runValue {p : I → B → A → ℝ} (ht : ∀ i b, ∑ a, p i b a = 1)
    (o : I → B) (V : (I → A) → ℝ) :
    (∑ x, (∏ i, p i (o i) (x i)) * V x) =
    ∑ π, mass p π * V (fun i => π i (o i)) := by
  simp_rw [runMass ht o, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro π _
  simp [ite_mul]

/-- A bound for every deterministic policy implies the weighted bound.
The observation map is arbitrary and may be very far from injective. -/
theorem weighted (obs : Ω → I → B) (w : I → B → A → ℝ)
    (V : Ω → (I → A) → ℝ) (M T : ℝ)
    (hM : 0 < M) (hw : ∀ i b a, 0 ≤ w i b a)
    (ht : ∀ i b, ∑ a, w i b a = M)
    (bound : ∀ π : I → B → A, ∑ ω, V ω (fun i => π i (obs ω i)) ≤ T) :
    (∑ ω, ∑ x : I → A, (∏ i, w i (obs ω i) (x i)) * V ω x) ≤ M ^ Fintype.card I * T := by
  let p : I → B → A → ℝ := fun i b a => w i b a / M
  have hp : ∀ i b, ∑ a, p i b a = 1 := by
    intro i b
    simp only [p, ← sum_div, ht, div_self hM.ne']
  have ht' : ∑ π, mass p π = 1 := by
    unfold mass
    rw [← Fintype.prod_sum]
    simp_rw [show ∀ i, ∑ f, policyMass (p i) f = 1 from fun i => policyTotal (hp i)]
    simp
  have hp0 : ∀ π, 0 ≤ mass p π := by
    intro π
    exact prod_nonneg fun i _ => prod_nonneg fun t _ => div_nonneg (hw _ _ _) hM.le
  have he (ω : Ω) (x : I → A) :
      (∏ i, w i (obs ω i) (x i)) = M ^ Fintype.card I * (∏ i, p i (obs ω i) (x i)) := by
    simp only [p, prod_div_distrib, prod_const, card_univ]
    exact (mul_div_cancel₀ _ (pow_ne_zero _ hM.ne')).symm
  simp_rw [he, mul_assoc, ← mul_sum, runValue hp]
  rw [sum_comm (f := fun ω π => mass p π * V ω (fun i => π i (obs ω i)))]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hM.le _)
  calc
    _ ≤ ∑ π, mass p π * T := by
      apply sum_le_sum
      intro π _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (bound π) (hp0 π)
    _ = T := by rw [← sum_mul, ht', one_mul]

omit [Fintype I] [DecidableEq I] in
private theorem prod_le_prod_aux {f g : I → ℝ} (s : Finset I) (hf : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact mul_le_mul (h i) ih (prod_nonneg (fun j _ => hf j)) ((hf i).trans (h i))

/-- Unused mass can be moved to any one action. This is useful when the
sum over all permitted lists is bounded, but the number of lists varies. -/
theorem weighted_le [Nonempty A] (obs : Ω → I → B) (w : I → B → A → ℝ)
    (V : Ω → (I → A) → ℝ) (M T : ℝ)
    (hM : 0 < M) (hw : ∀ i b a, 0 ≤ w i b a) (hV : ∀ ω x, 0 ≤ V ω x)
    (ht : ∀ i b, ∑ a, w i b a ≤ M)
    (bound : ∀ π : I → B → A, ∑ ω, V ω (fun i => π i (obs ω i)) ≤ T) :
    (∑ ω, ∑ x : I → A, (∏ i, w i (obs ω i) (x i)) * V ω x) ≤ M ^ Fintype.card I * T := by
  let a₀ := Classical.arbitrary A
  let u := fun i b a => w i b a + if a = a₀ then M - ∑ y, w i b y else 0
  have hwu (i : I) (b : B) (a : A) : w i b a ≤ u i b a := by
    apply le_add_of_nonneg_right
    split
    · exact sub_nonneg.mpr (ht i b)
    · exact le_rfl
  have hu (i : I) (b : B) : ∑ a, u i b a = M := by
    simp [u, sum_add_distrib]
  refine le_trans ?_ (weighted obs u V M T hM (fun i b a => (hw i b a).trans (hwu i b a)) hu bound)
  exact sum_le_sum fun ω _ => sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_right
      (prod_le_prod_aux _ (fun i => hw i (obs ω i) (x i)) (fun i => hwu i (obs ω i) (x i))) (hV ω x)

end Caprace.Sampling
#print axioms Caprace.Sampling.weighted_le
