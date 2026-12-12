import K55.SlopeBase

/-! The upper limiting orbit norm and its transformation laws. -/

noncomputable section
set_option autoImplicit false

namespace K55

open Filter Function

variable {K E : Type*} [NormedField K] [AddCommGroup E] [Module K E]

def SlopeSimple (P Q : SlopeOp K E) : Prop :=
  ∀ S : Submodule K E, (∀ x ∈ S, P x ∈ S) → (∀ x ∈ S, Q x ∈ S) → S = ⊥ ∨ S = ⊤

theorem SlopeSimple.symm {P Q : SlopeOp K E} (h : SlopeSimple P Q) : SlopeSimple Q P :=
  fun S hp hq ↦ h S hq hp

private lemma mul_limsup_real {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hb : ∃ D, ∀ n, f n ≤ D) {c : ℝ} (hc : 0 < c) :
    limsup (fun n ↦ c * f n) atTop = c * limsup f atTop := by
  obtain ⟨D,hD⟩ := hb
  exact ((OrderIso.mulLeft₀ c hc).limsup_apply
    (isBoundedUnder_of_eventually_le (Eventually.of_forall hD))
    (isCoboundedUnder_le_of_le _ hf)
    (isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_left (hD n) hc.le))
    (isCoboundedUnder_le_of_le _ fun n ↦ mul_nonneg hc.le (hf n))).symm

namespace SlopeGauge

variable (p : SlopeGauge K E) (P : SlopeOp K E) {r : ℝ}

def seq (r : ℝ) (x : E) (n : ℕ) := p (P^[n] x) / r^n

def growth (r : ℝ) (x : E) : ℝ := limsup (p.seq P r x) atTop

lemma seq_nonneg (hr : 0 < r) (x : E) (n : ℕ) : 0 ≤ p.seq P r x n :=
  div_nonneg (p.nonneg _) (pow_nonneg hr.le _)

lemma seq_add (hr : 0 < r) (x y : E) (n : ℕ) :
    p.seq P r (x+y) n ≤ max (p.seq P r x n) (p.seq P r y n) := by
  have h := p.add_le (P^[n] x) (P^[n] y)
  unfold seq
  rw [P.iter_add]
  rcases le_total (p (P^[n] x)) (p (P^[n] y)) with hxy | hyx
  · rw [max_eq_right hxy] at h
    exact le_max_of_le_right (div_le_div_of_nonneg_right h (by positivity))
  · rw [max_eq_left hyx] at h
    exact le_max_of_le_left (div_le_div_of_nonneg_right h (by positivity))

lemma seq_smul (r : ℝ) (a : K) (x : E) (n : ℕ) :
    p.seq P r (a • x) n = ‖a‖ * p.seq P r x n := by
  unfold seq
  rw [P.iter_smul,p.smul,P.iter_σ_norm,mul_div_assoc]

lemma seq_step (hr : 0 < r) (x : E) (n : ℕ) :
    p.seq P r (P x) n = r * p.seq P r x (n+1) := by
  unfold seq
  rw [iterate_succ_apply, pow_succ]
  field_simp

lemma seq_other {Q : SlopeOp K E} {q : K} (hq : ‖q‖ = 1)
    (hc : ∀ x, P (Q x) = q • Q (P x)) (hr : 0 < r) {C : ℝ}
    (hC : ∀ x, p (Q x) ≤ C * p x) (x : E) (n : ℕ) :
    p.seq P r (Q x) n ≤ C * p.seq P r x n := by
  obtain ⟨c,hc1,e⟩ := P.iter_comm hq hc n x
  unfold seq
  rw [e,p.smul,hc1,one_mul,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hC _) (by positivity)

def boundedSpace (hr : 0 < r) : Submodule K E where
  carrier := {x | ∃ D, ∀ n, p.seq P r x n ≤ D}
  zero_mem' := ⟨0,fun n ↦ by simp [seq, P.iter_zero]⟩
  add_mem' := by
    rintro x y ⟨C,hC⟩ ⟨D,hD⟩
    exact ⟨max C D, fun n ↦ (p.seq_add P hr x y n).trans (max_le_max (hC n) (hD n))⟩
  smul_mem' := by
    rintro a x ⟨C,hC⟩
    refine ⟨‖a‖ * C,fun n ↦ ?_⟩
    rw [seq_smul]
    exact mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)


theorem bounded_of_simple {Q : SlopeOp K E} {q : K} (hq : ‖q‖ = 1)
    (hc : ∀ x, P (Q x) = q • Q (P x)) (hs : SlopeSimple P Q)
    (hr : 0 < r) {C : ℝ} (hC0 : 0 < C) (hC : ∀ x, p (Q x) ≤ C * p x)
    {u : E} (hu : u ≠ 0) (hu' : ∃ D, ∀ n, p.seq P r u n ≤ D) :
    ∀ x, ∃ D, ∀ n, p.seq P r x n ≤ D := by
  have h1 : ∀ x ∈ p.boundedSpace P hr, P x ∈ p.boundedSpace P hr := by
    rintro x ⟨D,hD⟩
    refine ⟨r*D,fun n ↦ ?_⟩
    rw [seq_step _ _ hr]
    exact mul_le_mul_of_nonneg_left (hD _) hr.le
  have h2 : ∀ x ∈ p.boundedSpace P hr, Q x ∈ p.boundedSpace P hr := by
    rintro x ⟨D,hD⟩
    exact ⟨C*D,fun n ↦ (p.seq_other P hq hc hr hC x n).trans
      (mul_le_mul_of_nonneg_left (hD n) hC0.le)⟩
  rcases hs _ h1 h2 with h | h
  · have hx : u ∈ p.boundedSpace P hr := hu'
    rw [h] at hx
    exact (hu ((Submodule.mem_bot K).mp hx)).elim
  · intro x
    show x ∈ p.boundedSpace P hr
    rw [h]
    trivial

variable (hr : 0 < r) (hb : ∀ x, ∃ D, ∀ n, p.seq P r x n ≤ D)

include hb in
lemma seq_bdd (x : E) : IsBoundedUnder (· ≤ ·) atTop (p.seq P r x) := by
  obtain ⟨D,hD⟩ := hb x
  exact isBoundedUnder_of_eventually_le (Eventually.of_forall hD)

include hr hb in
lemma growth_nonneg (x : E) : 0 ≤ p.growth P r x :=
  le_limsup_of_frequently_le (Eventually.of_forall (p.seq_nonneg P hr x)).frequently
    (p.seq_bdd P hb x)

include hr hb in
lemma growth_add (x y : E) :
    p.growth P r (x+y) ≤ max (p.growth P r x) (p.growth P r y) := by
  have hco := fun z ↦ isCoboundedUnder_le_of_le atTop (p.seq_nonneg P hr z)
  have hbd := p.seq_bdd P hb
  unfold growth
  rw [← limsup_max (hco x) (hco y) (hbd x) (hbd y)]
  exact limsup_le_limsup (Eventually.of_forall (p.seq_add P hr x y))
    (hco (x+y)) ((hbd x).sup (hbd y))

include hr hb in
lemma growth_smul (a : K) (x : E) :
    p.growth P r (a • x) = ‖a‖ * p.growth P r x := by
  by_cases ha : a = 0
  · simp only [ha,zero_smul,norm_zero,zero_mul]
    unfold growth seq
    simp [P.iter_zero]
  unfold growth
  rw [show p.seq P r (a • x) = fun n ↦ ‖a‖ * p.seq P r x n from
    funext (p.seq_smul P r a x)]
  exact mul_limsup_real (p.seq_nonneg P hr x) (hb x) (norm_pos_iff.mpr ha)

include hr hb in
lemma growth_step (x : E) : p.growth P r (P x) = r * p.growth P r x := by
  obtain ⟨D,hD⟩ := hb x
  unfold growth
  rw [show p.seq P r (P x) = fun n ↦ r * p.seq P r x (n+1) from
    funext (p.seq_step P hr x),
    mul_limsup_real (f := fun n ↦ p.seq P r x (n+1))
      (fun n ↦ p.seq_nonneg P hr x _) ⟨D,fun _ ↦ hD _⟩ hr, limsup_nat_add]

include hr hb in
lemma growth_other {Q : SlopeOp K E} {q : K} (hq : ‖q‖ = 1)
    (hc : ∀ x, P (Q x) = q • Q (P x)) {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ x, p (Q x) ≤ C * p x) (x : E) :
    p.growth P r (Q x) ≤ C * p.growth P r x := by
  obtain ⟨D,hD⟩ := hb x
  unfold growth
  rw [← mul_limsup_real (p.seq_nonneg P hr x) (hb x) hC0]
  exact limsup_le_limsup (Eventually.of_forall (p.seq_other P hq hc hr hC x))
    (isCoboundedUnder_le_of_le atTop (p.seq_nonneg P hr _))
    (isBoundedUnder_of_eventually_le <| Eventually.of_forall fun n ↦
      mul_le_mul_of_nonneg_left (hD n) hC0.le)

include hr hb in
lemma growth_other_eq {Q : SlopeOp K E} {q : K} (hq : ‖q‖ = 1)
    (hc : ∀ x, P (Q x) = q • Q (P x)) {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ x, p (Q x) = C * p x) (x : E) :
    p.growth P r (Q x) = C * p.growth P r x := by
  have e : p.seq P r (Q x) = fun n ↦ C * p.seq P r x n := by
    funext n
    obtain ⟨c,hc1,e⟩ := P.iter_comm hq hc n x
    unfold seq
    rw [e,p.smul,hc1,one_mul,hC,mul_div_assoc]
  unfold growth
  rw [e]
  exact mul_limsup_real (p.seq_nonneg P hr x) (hb x) hC0


include hr hb in
lemma growth_zero_iff {Q : SlopeOp K E} {q : K} (hq : ‖q‖ = 1)
    (hc : ∀ x, P (Q x) = q • Q (P x)) {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ x, p (Q x) ≤ C * p x) (hs : SlopeSimple P Q)
    {u : E} (hu : 0 < p.growth P r u) (x : E) :
    p.growth P r x = 0 ↔ x = 0 := by
  have hz : p.growth P r 0 = 0 := by unfold growth seq; simp [P.iter_zero]
  let S : Submodule K E := {
    carrier := {v | p.growth P r v = 0}
    zero_mem' := hz
    add_mem' := by
      intro a b ha hb'
      show p.growth P r (a+b) = 0
      change p.growth P r a = 0 at ha
      change p.growth P r b = 0 at hb'
      apply le_antisymm _ (p.growth_nonneg P hr hb _)
      exact (p.growth_add P hr hb a b).trans (max_le ha.le hb'.le)
    smul_mem' := by
      intro a b hb'
      change p.growth P r b = 0 at hb'
      show p.growth P r (a • b) = 0
      rw [p.growth_smul P hr hb,hb',mul_zero] }
  have h1 : ∀ v ∈ S, P v ∈ S := by
    intro v hv
    change p.growth P r v = 0 at hv
    show p.growth P r (P v) = 0
    rw [p.growth_step P hr hb, hv, mul_zero]
  have h2 : ∀ v ∈ S, Q v ∈ S := by
    intro v hv
    change p.growth P r v = 0 at hv
    show p.growth P r (Q v) = 0
    have h := p.growth_other P hr hb hq hc hC0 hC v
    rw [hv,mul_zero] at h
    exact le_antisymm h (p.growth_nonneg P hr hb _)
  rcases hs S h1 h2 with h|h
  · change x ∈ S ↔ x = 0
    rw [h,Submodule.mem_bot]
  · have hx : u ∈ S := by rw [h]; trivial
    exact (hu.ne' hx).elim

end SlopeGauge
end K55
