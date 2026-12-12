import Mathlib

/-! Clearing denominators of bounded submodules in a Laurent extension. -/

noncomputable section
set_option autoImplicit false
namespace K55.Residue

/-- The polynomial ring S, its Laurent extension T and the absolute value at zero. -/
structure Step (K : Type*) [Field K] where
  S : Subring K
  T : Subring K
  t : K
  v : AbsoluteValue K ℝ
  inc : S ≤ T
  t_mem : t ∈ S
  inv_mem : t⁻¹ ∈ T
  t_pos : 0 < v t
  t_lt : v t < 1
  integral : ∀ a ∈ S, v a ≤ 1
  divide : ∀ a ∈ S, v a < 1 → ∃ b ∈ S, a = t * b
  clear : ∀ a ∈ T, ∃ n : ℕ, t ^ n * a ∈ S

namespace Step
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (D : Step K)

lemma t_ne : D.t ≠ 0 := (D.v.pos_iff.mp D.t_pos)

lemma no_pole {a : K} (ha : a ∈ D.T) (hv : D.v a ≤ 1) : a ∈ D.S := by
  obtain ⟨n, hn⟩ := D.clear a ha
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    rw [pow_succ', mul_assoc] at hn
    apply ih
    have hlt : D.v (D.t * (D.t ^ n * a)) < 1 := by
      rw [map_mul, map_mul, map_pow]
      have ht := pow_le_one₀ D.t_pos.le D.t_lt.le (n := n)
      exact lt_of_le_of_lt (mul_le_of_le_one_right D.t_pos.le
        ((mul_le_of_le_one_left (D.v.nonneg _) ht).trans hv)) D.t_lt
    obtain ⟨b, hb, e⟩ := D.divide _ hn hlt
    exact (mul_left_cancel₀ D.t_ne e).symm ▸ hb

variable [IsFractionRing D.S K]

lemma clear_coordinate (M : Submodule D.T V) (hM : M.FG) (f : V →ₗ[K] K) :
    ∃ d ∈ D.S, d ≠ 0 ∧ ∀ x ∈ M, d * f x ∈ D.T := by
  obtain ⟨s, hs⟩ := hM
  obtain ⟨⟨d, hd⟩, h⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors D.S) s f
  refine ⟨d, d.property, ?_, ?_⟩
  · exact fun hz => (mem_nonZeroDivisors_iff_ne_zero.mp hd) (Subtype.ext hz)
  rw [← hs]
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha⟩ := h y hy
    change (a : K) = (d : K) * f y at ha
    rw [← ha]
    exact D.inc a.property
  | zero => rw [map_zero, mul_zero]; exact D.T.zero_mem
  | add x y _ _ hx hy => rw [map_add, mul_add]; exact D.T.add_mem hx hy
  | smul c x _ hx =>
    rw [Subring.smul_def, map_smul, smul_eq_mul, mul_left_comm]
    exact D.T.mul_mem c.property hx

lemma clear_bounded (M : Submodule D.T V) (hM : M.FG) (N : Submodule D.S V)
    (inc : ∀ x ∈ N, x ∈ M) (f : V →ₗ[K] K)
    (h : ∃ B : ℝ, 0 < B ∧ ∀ x ∈ N, D.v (f x) ≤ B) :
    ∃ c : K, c ≠ 0 ∧ ∀ x ∈ N, c * f x ∈ D.S := by
  obtain ⟨d, hd, hd0, hdf⟩ := D.clear_coordinate M hM f
  obtain ⟨B, hB, hbound⟩ := h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hB) D.t_lt
  refine ⟨D.t ^ n * d, mul_ne_zero (pow_ne_zero _ D.t_ne) hd0, fun x hx => ?_⟩
  rw [mul_assoc]
  apply D.no_pole (D.T.mul_mem (D.T.pow_mem (D.inc D.t_mem) _) (hdf x (inc x hx)))
  rw [map_mul, map_mul, map_pow]
  exact (mul_le_mul_of_nonneg_left
    (le_trans (mul_le_of_le_one_left (D.v.nonneg _) (D.integral d hd)) (hbound x hx))
      (pow_nonneg D.t_pos.le _)).trans (lt_div_iff₀ hB |>.mp hn).le

/-- A polynomial submodule of a finite Laurent module is finite whenever
all its coordinates have bounded pole order. -/
theorem finite_bounded [IsNoetherianRing D.S] {ι : Type*} [Finite ι]
    (b : Module.Basis ι K V) (M : Submodule D.T V) (hM : M.FG) (N : Submodule D.S V)
    (inc : ∀ x ∈ N, x ∈ M) (h : ∀ i, ∃ B : ℝ, 0 < B ∧ ∀ x ∈ N, D.v (b.coord i x) ≤ B) :
    Module.Finite D.S N := by
  choose c hc hmem using fun i => D.clear_bounded M hM N inc (b.coord i) (h i)
  let F : N →ₗ[D.S] (ι → D.S) := {
    toFun x i := ⟨_, hmem i x x.property⟩
    map_add' x y := by
      funext i
      apply Subtype.ext
      change c i * b.coord i (x.val + y.val) = c i * b.coord i x.val + c i * b.coord i y.val
      rw [map_add, mul_add]
    map_smul' a x := by
      funext i
      apply Subtype.ext
      change c i * b.coord i ((a : K) • x.val) = (a : K) * (c i * b.coord i x.val)
      rw [map_smul, smul_eq_mul, mul_left_comm] }
  apply Module.Finite.of_injective F
  intro x y e
  apply Subtype.ext
  apply b.ext_elem_iff.mpr
  intro i
  apply mul_left_cancel₀ (hc i)
  exact congrArg Subtype.val (congrFun e i)

end Step
end K55.Residue
