import Mathlib

/-! Adapted nonarchimedean norms for pairs of isometric semilinear operators. -/

noncomputable section
set_option autoImplicit false
namespace K55

open Finset Function Filter

structure SlopeOp (K E : Type*) [NormedField K] [AddCommGroup E] [Module K E] where
  toAddEquiv : E ≃+ E
  σ : K ≃+* K
  σ_norm : ∀ a, ‖σ a‖ = ‖a‖
  smul : ∀ (a : K) x, toAddEquiv (a • x) = σ a • toAddEquiv x

structure SlopeGauge (K E : Type*) [NormedField K] [AddCommGroup E] [Module K E] where
  toFun : E → ℝ
  nonneg : ∀ x, 0 ≤ toFun x
  zero_iff : ∀ x, toFun x = 0 ↔ x = 0
  add_le : ∀ x y, toFun (x+y) ≤ max (toFun x) (toFun y)
  smul : ∀ (a : K) x, toFun (a • x) = ‖a‖ * toFun x

variable {K E : Type*} [NormedField K] [AddCommGroup E] [Module K E]

instance : CoeFun (SlopeOp K E) (fun _ ↦ E → E) := ⟨fun P ↦ P.toAddEquiv⟩
instance : CoeFun (SlopeGauge K E) (fun _ ↦ E → ℝ) := ⟨SlopeGauge.toFun⟩

namespace SlopeOp

variable (P : SlopeOp K E)

@[simp] lemma map_zero : P 0 = 0 := _root_.map_zero P.toAddEquiv

lemma add (x y : E) : P (x+y) = P x + P y := map_add P.toAddEquiv x y

lemma iter_add (n : ℕ) (x y : E) :
    P^[n] (x + y) = P^[n] x + P^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate_succ_apply', ih, P.add]

lemma iter_zero (n : ℕ) : P^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, P.map_zero]

lemma iter_smul (n : ℕ) (a : K) (x : E) :
    P^[n] (a • x) = P.σ^[n] a • P^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate_succ_apply', ih, P.smul]

lemma iter_σ_norm (n : ℕ) (a : K) : ‖P.σ^[n] a‖ = ‖a‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', P.σ_norm, ih]

lemma iter_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → E) :
    P^[n] (∑ i ∈ s, f i) = ∑ i ∈ s, P^[n] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, P.iter_zero]
  | @insert a s ha ih => rw [sum_insert ha, P.iter_add, ih, sum_insert ha]

lemma iter_comm {Q : SlopeOp K E} {q : K} (hq : ‖q‖ = 1)
    (hc : ∀ x, P (Q x) = q • Q (P x)) (n : ℕ) (x : E) :
    ∃ c : K, ‖c‖ = 1 ∧ P^[n] (Q x) = c • Q (P^[n] x) := by
  induction n with
  | zero => exact ⟨1, norm_one, by simp⟩
  | succ n ih =>
    obtain ⟨c,hc1,he⟩ := ih
    refine ⟨P.σ c * q, by rw [norm_mul, P.σ_norm, hc1, hq, mul_one], ?_⟩
    rw [iterate_succ_apply', he, P.smul, hc, mul_smul, iterate_succ_apply']

end SlopeOp

namespace SlopeGauge

variable (p : SlopeGauge K E)

@[simp] lemma map_zero : p 0 = 0 := (p.zero_iff 0).mpr rfl

lemma pos {x : E} (hx : x ≠ 0) : 0 < p x :=
  lt_of_le_of_ne (p.nonneg x) fun h ↦ hx ((p.zero_iff x).mp h.symm)

lemma sum_le {ι : Type*} (s : Finset ι) (f : ι → E) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, p (f i) ≤ b) : p (∑ i ∈ s, f i) ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (p.add_le _ _).trans (max_le (h a (mem_insert_self ..))
      (ih fun i hi ↦ h i (mem_insert_of_mem hi)))

lemma sum_lt {ι : Type*} (s : Finset ι) (f : ι → E) {b : ℝ} (hb : 0 < b)
    (h : ∀ i ∈ s, p (f i) < b) : p (∑ i ∈ s, f i) < b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (p.add_le _ _).trans_lt (max_lt (h a (mem_insert_self ..))
      (ih fun i hi ↦ h i (mem_insert_of_mem hi)))

end SlopeGauge

section Comparison

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]

theorem SlopeGauge.coordBound (p : SlopeGauge 𝕜 V) (f : V →ₗ[𝕜] 𝕜) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖f x‖ ≤ C * p x := by
  let : Norm V := ⟨p⟩
  have core : NormedSpace.Core 𝕜 V := {
    norm_nonneg := p.nonneg
    norm_smul := p.smul
    norm_triangle := fun x y ↦ (p.add_le x y).trans (max_le
      (le_add_of_nonneg_right (p.nonneg y)) (le_add_of_nonneg_left (p.nonneg x)))
    norm_eq_zero_iff := p.zero_iff }
  let := NormedAddCommGroup.ofCore core
  let := NormedSpace.ofCore core
  let g := LinearMap.toContinuousLinearMap f
  refine ⟨‖g‖+1, by positivity, fun x ↦ ?_⟩
  exact (g.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (p.nonneg x))

theorem SlopeGauge.opBound (p : SlopeGauge 𝕜 V) (Q : SlopeOp 𝕜 V) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, p (Q x) ≤ C * p x := by
  let b := Module.finBasis 𝕜 V
  choose D hD hd using fun i ↦ p.coordBound (b.coord i)
  let f := fun i ↦ D i * p (Q (b i))
  obtain ⟨C,hC⟩ := (Set.finite_range f).bddAbove
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right ..), fun x ↦ ?_⟩
  have e : Q x = ∑ i, Q (b.repr x i • b i) := by
    simpa only [b.sum_repr] using
      (map_sum Q.toAddEquiv (fun i ↦ b.repr x i • b i) univ)
  rw [e]
  apply p.sum_le _ _ (mul_nonneg ((zero_le_one' ℝ).trans (le_max_right ..)) (p.nonneg x))
  intro i _
  rw [Q.smul, p.smul, Q.σ_norm]
  have hi : ‖b.repr x i‖ ≤ D i * p x := hd i x
  calc
    _ ≤ (D i * p x) * p (Q (b i)) := mul_le_mul_of_nonneg_right hi (p.nonneg _)
    _ = f i * p x := by unfold f; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((hC (Set.mem_range_self i)).trans
        (le_max_left ..)) (p.nonneg x)

end Comparison

def SlopeGauge.standard (K E : Type*) [NormedField K] [IsUltrametricDist K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] : SlopeGauge K E where
  toFun x := ‖(Module.finBasis K E).equivFun x‖
  nonneg x := norm_nonneg _
  zero_iff x := by simp
  add_le x y := by
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  smul a x := by rw [map_smul, norm_smul]

end K55
