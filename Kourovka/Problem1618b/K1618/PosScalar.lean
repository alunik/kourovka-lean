import Mathlib

/-!
The ordered coefficient ring for the lift. A pair records the value at a positive
transcendental number and the specialization at -1. The common denominator
-X(2+X) takes value 1 at -1, so the second coordinate needs no denominators.
-/
noncomputable section
namespace K1618
namespace PosScalar
open Polynomial

private def ξ : ℝ := liouvilleNumber ↑(2 : ℕ)

private theorem ξ_trans : Transcendental ℤ ξ :=
  transcendental_liouvilleNumber (le_refl 2)

private theorem ξ_pos : 0 < ξ := by
  refine lt_of_le_of_ne ?_ ξ_trans.ne_zero.symm
  unfold ξ liouvilleNumber
  exact tsum_nonneg fun i => by positivity

private def denom : ℤ[X] := -(X * (2 + X))

private theorem denom_spec : aeval (-1 : ℤ) denom = 1 := by
  norm_num [denom]

private theorem denom_val : aeval ξ denom = -(ξ * (2 + ξ)) := by
  simp only [denom, map_neg, map_mul, map_add, map_ofNat, aeval_X]

private def graph : Subring (ℝ × ℤ) where
  carrier := {a | ∃ (P : ℤ[X]) (n : ℕ), aeval ξ P = a.1 * (aeval ξ denom)^n ∧
    aeval (-1 : ℤ) P = a.2}
  zero_mem' := by exact ⟨0, 0, by simp, by simp⟩
  one_mem' := by exact ⟨1, 0, by simp, by simp⟩
  neg_mem' := by
    rintro a ⟨P, n, h, k⟩
    exact ⟨-P, n, by simp [h], by simp [k]⟩
  add_mem' := by
    rintro a b ⟨P, n, h, k⟩ ⟨Q, m, r, s⟩
    refine ⟨P * denom^m + Q * denom^n, n + m, ?_, ?_⟩
    · simp only [map_add, map_mul, map_pow, h, r, Prod.fst_add, pow_add]
      ring
    · simp only [map_add, map_mul, map_pow, k, s, denom_spec, one_pow, mul_one, Prod.snd_add]
  mul_mem' := by
    rintro a b ⟨P, n, h, k⟩ ⟨Q, m, r, s⟩
    refine ⟨P * Q, n + m, ?_, ?_⟩
    · simp only [map_mul, h, r, Prod.fst_mul, pow_add]
      ring
    · simp only [map_mul, k, s, Prod.snd_mul]

/-- Ordered ring of coefficients. -/
def B : Type := ↥graph

instance : CommRing B := inferInstanceAs (CommRing ↥graph)

def realVal : B →+* ℝ := (RingHom.fst ℝ ℤ).comp graph.subtype

/-- Evaluation at -1. -/
def p : B →+* ℤ := (RingHom.snd ℝ ℤ).comp graph.subtype

theorem realVal_injective : Function.Injective realVal := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  change a.1 = b.1 at h
  rcases ha with ⟨P, n, hP, kP⟩
  rcases hb with ⟨Q, m, hQ, kQ⟩
  have hz : P * denom^m - Q * denom^n = 0 := by
    apply transcendental_iff.mp ξ_trans
    simp only [map_sub, map_mul, map_pow, hP, hQ, h]
    ring
  have hs := congrArg (aeval (-1 : ℤ)) hz
  simp only [map_zero, map_sub, map_mul, map_pow, denom_spec, one_pow, mul_one,
    kP, kQ, sub_eq_zero] at hs
  exact Subtype.ext (Prod.ext h hs)

instance : LinearOrder B := LinearOrder.lift' realVal realVal_injective

instance : IsStrictOrderedRing B :=
  Function.Injective.isStrictOrderedRing realVal (map_zero _) (map_one _) (map_add _)
    (map_mul _) Iff.rfl Iff.rfl

private def x : B :=
  ⟨(ξ,-1), X, 0, by simp, by simp⟩

private def xi : B := by
  refine ⟨(ξ⁻¹,-1), -(2 + X), 1, ?_, ?_⟩
  · simp only [map_neg, map_add, map_ofNat, aeval_X, pow_one, denom_val]
    field_simp [ξ_pos.ne']
  · norm_num

private def yi : B := by
  refine ⟨((2 + ξ)⁻¹,1), -X, 1, ?_, ?_⟩
  · simp only [map_neg, aeval_X, pow_one, denom_val]
    have h : 0 < 2 + ξ := by have := ξ_pos; positivity
    field_simp [h.ne']
  · norm_num

/-- The two distinguished positive units. -/
def X₀ : Bˣ := Units.mkOfMulEqOne x xi (by
  apply realVal_injective
  change ξ * ξ⁻¹ = 1
  exact mul_inv_cancel₀ ξ_pos.ne')

def Y₀ : Bˣ := Units.mkOfMulEqOne (2 + x) yi (by
  apply realVal_injective
  rw [map_mul, map_add, map_ofNat, map_one]
  change (2 + ξ) * (2 + ξ)⁻¹ = 1
  apply mul_inv_cancel₀
  have := ξ_pos
  positivity)

theorem Y₀_eq : (Y₀ : B) = 2 + (X₀ : B) := rfl

theorem X₀_pos : (0:B) < X₀ := ξ_pos

theorem Y₀_pos : (0:B) < Y₀ := by
  rw [Y₀_eq]
  have := X₀_pos
  positivity

@[simp] theorem p_X₀ : p X₀ = -1 := rfl

@[simp] theorem p_Y₀ : p Y₀ = 1 := by
  rw [Y₀_eq, map_add, map_ofNat, p_X₀]
  norm_num

theorem pos_zpow (x : Bˣ) (hx : (0:B) < x) (n : ℤ) : (0:B) < ↑(x ^ n) := by
  change (0 : ℝ) < realVal ↑(x ^ n)
  let f := Units.map realVal.toMonoidHom
  change (0 : ℝ) < ↑(f (x ^ n))
  rw [map_zpow, Units.val_zpow_eq_zpow_val]
  exact zpow_pos (show 0 < (↑(f x) : ℝ) from hx) n

end PosScalar
end K1618
