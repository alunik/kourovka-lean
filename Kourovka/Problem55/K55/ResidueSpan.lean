import K55.ResidueBall

/-! Clearing a denominator which is a unit at the chosen place. -/

noncomputable section
set_option autoImplicit false
namespace K55.Residue

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {D : Step K}

namespace Step
variable (D) (M : Submodule D.T V)

/-- A denominator for any vector in the span of the Laurent module. -/
theorem smul_mem [IsFractionRing D.S K] (x : V) (hx : x ∈ Submodule.span K (M : Set V)) :
    ∃ d ∈ D.S, d ≠ 0 ∧ d • x ∈ M := by
  have sm {a : K} (ha : a ∈ D.S) {y : V} (hy : y ∈ M) : a • y ∈ M :=
    M.smul_mem (⟨a, D.inc ha⟩ : D.T) hy
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨1, D.S.one_mem, one_ne_zero, by rwa [one_smul]⟩
  | zero => exact ⟨1, D.S.one_mem, one_ne_zero, by rw [smul_zero]; exact M.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨d, hd, hd0, hdx⟩ := hx
    obtain ⟨e, he, he0, hey⟩ := hy
    refine ⟨d*e, D.S.mul_mem hd he, mul_ne_zero hd0 he0, ?_⟩
    rw [smul_add, mul_smul, mul_smul, smul_comm d e x]
    exact M.add_mem (sm he hdx) (sm hd hey)
  | smul a x _ hx =>
    obtain ⟨d, hd, hd0, hdx⟩ := hx
    obtain ⟨⟨e, he⟩, b, hb⟩ := IsLocalization.exists_integer_multiple (nonZeroDivisors D.S) a
    have he0 : (e : K) ≠ 0 := fun hz => mem_nonZeroDivisors_iff_ne_zero.mp he (Subtype.ext hz)
    change (b : K) = (e : K) * a at hb
    refine ⟨(e:K)*d, D.S.mul_mem e.property hd, mul_ne_zero he0 hd0, ?_⟩
    rw [mul_smul, smul_comm d a, ← mul_smul, ← hb]
    exact sm b.property hdx

/-- Divide by t while it divides the denominator. The absolute value
stops this process, and Laurent stability keeps the vector in the module. -/
theorem smul_mem_unit [IsFractionRing D.S K] (x : V) (hx : x ∈ Submodule.span K (M : Set V)) :
    ∃ d ∈ D.S, D.v d = 1 ∧ d • x ∈ M := by
  obtain ⟨d, hd, hd0, hdx⟩ := D.smul_mem M x hx
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (D.v.pos_iff.mpr hd0) D.t_lt
  clear hd0
  induction n generalizing d with
  | zero =>
    rw [pow_zero] at hn
    exact absurd hn (not_lt.mpr (D.integral _ hd))
  | succ n ih =>
    rcases (D.integral d hd).eq_or_lt with h|h
    · exact ⟨_, hd, h, hdx⟩
    obtain ⟨b, hb, rfl⟩ := D.divide _ hd h
    rw [pow_succ', map_mul] at hn
    refine ih b hb ?_ (lt_of_mul_lt_mul_left hn D.t_pos.le)
    have h' : D.t⁻¹ • ((D.t*b) • x) ∈ M := M.smul_mem (⟨_, D.inv_mem⟩ : D.T) hdx
    rwa [← mul_smul, inv_mul_cancel_left₀ D.t_ne] at h'

end Step

namespace Constants
variable {k : Type*} [Field k] [Algebra k K] [Module k V] [IsScalarTower k K V]
  (C : Constants D k) (p : Gauge D.v V) (M : Submodule D.T V)

lemma reduce_surjective (y : C.Space p) : ∃ x, ∃ hx : p x ≤ 1, C.reduce p x hx = y := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨x.val, x.property, rfl⟩

theorem image_spans [IsFractionRing D.S K] (hspan : Submodule.span K (M : Set V) = ⊤) :
    Submodule.span k (C.image p M : Set (C.Space p)) = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨x, hx, rfl⟩ := C.reduce_surjective p y
  obtain ⟨d, hd, hd1, hdx⟩ := D.smul_mem_unit M x (hspan.symm ▸ Submodule.mem_top)
  obtain ⟨r, _, b, hb, e⟩ := C.split _ hd
  have hr : r ≠ 0 := by
    intro h
    rw [h, map_zero, zero_add] at e
    rw [e, map_mul] at hd1
    exact (ne_of_lt ((mul_le_of_le_one_right D.t_pos.le (D.integral _ hb)).trans_lt D.t_lt)) hd1
  have hp : p (d • x) ≤ 1 := by rwa [p.smul, hd1, one_mul]
  have hmem : C.reduce p (d • x) hp ∈ Submodule.span k (C.image p M : Set (C.Space p)) :=
    Submodule.subset_span (show C.reduce p _ _ ∈ C.image p M from ⟨_, hdx, hp, rfl⟩)
  rw [C.reduce_coeff p hb e hx hp] at hmem
  simpa only [inv_smul_smul₀ hr] using
    (Submodule.span k (C.image p M : Set (C.Space p))).smul_mem r⁻¹ hmem

theorem space_finite [IsFractionRing D.S K] [Module.Finite D.S (D.bounded p M)]
    (hspan : Submodule.span K (M : Set V) = ⊤) : Module.Finite k (C.Space p) := by
  obtain ⟨s, hs⟩ := C.image_fg p M
  have he := C.image_spans p M hspan
  rw [← hs, Submodule.span_span_of_tower] at he
  exact Module.Finite.of_fg_top ⟨s, he⟩

end Constants
end K55.Residue
