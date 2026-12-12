import Mathlib

/-! Polynomial comparison for a semilinear change of variable. -/

noncomputable section
namespace K55.Laurent
open Polynomial

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def transform (φ : k →+* k) (a : k) (p : k[X]) : k[X] :=
  (p.map φ).comp (C a * X)

theorem transform_coeff (φ : k →+* k) (a : k) (p : k[X]) (n : ℕ) :
    (transform φ a p).coeff n = φ (p.coeff n) * a ^ n := by
  rw [transform, comp_C_mul_X_coeff, coeff_map]

theorem transform_natDegree (φ : k →+* k) {a : k} (ha : a ≠ 0) (p : k[X]) :
    (transform φ a p).natDegree = p.natDegree := by
  rw [transform, natDegree_comp, natDegree_C_mul_X _ ha, mul_one,
    natDegree_map_eq_of_injective φ.injective]

theorem transform_leadingCoeff (φ : k →+* k) {a : k} (ha : a ≠ 0) (p : k[X]) :
    (transform φ a p).leadingCoeff = φ p.leadingCoeff * a ^ p.natDegree := by
  rw [leadingCoeff, transform_natDegree φ ha, transform_coeff]
  rfl

theorem transform_ne (φ : k →+* k) {a : k} (ha : a ≠ 0) {p : k[X]} (hp : p ≠ 0) :
    transform φ a p ≠ 0 := by
  rw [← leadingCoeff_ne_zero, transform_leadingCoeff φ ha]
  exact mul_ne_zero ((map_ne_zero φ).mpr (leadingCoeff_ne_zero.mpr hp)) (pow_ne_zero _ ha)

variable {φ : k →+* k} {τ : RingAut K} {a : k} {t : K}
  (hφ : (algebraMap k K).comp φ = τ.toRingHom.comp (algebraMap k K))
  (ht : τ t = algebraMap k K a * t)

include hφ ht in
theorem transform_aeval (p : k[X]) :
    aeval t (transform φ a p) = τ (aeval t p) := by
  rw [transform, aeval_comp, map_mul, aeval_C, aeval_X, ← ht]
  exact (map_aeval_eq_aeval_map hφ p t).symm

include hφ ht in
theorem minpoly_constant (ha : a ≠ 0) (hint : IsIntegral k t) :
    φ ((minpoly k t).coeff 0) = (minpoly k t).coeff 0 * a ^ (minpoly k t).natDegree := by
  let p := minpoly k t
  have hm : p.Monic := minpoly.monic hint
  have hr : aeval t (transform φ a p) = 0 := by
    rw [transform_aeval hφ ht, show aeval t p = 0 from minpoly.aeval k t, map_zero]
  have he := eq_mul_leadingCoeff_of_monic_of_dvd_of_natDegree_le hm
    (minpoly.dvd k t hr) (transform_natDegree φ ha p).le
  have h := congrArg (fun q : k[X] => q.coeff 0) he
  simpa only [transform_coeff, pow_zero, mul_one, coeff_mul_C, transform_leadingCoeff φ ha,
    hm.leadingCoeff, map_one, one_mul] using h

include hφ ht in
theorem rational_compare {p q : k[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (ha : a ≠ 0) {w : k} (hw : w ≠ 0) (ht' : Transcendental k t)
    (m n : ℕ)
    (he : τ (aeval t p) * aeval t q * t ^ m =
      aeval t p * τ (aeval t q) * algebraMap k K w * t ^ n) :
    m = n ∧ φ (p.leadingCoeff / q.leadingCoeff) * a ^ p.natDegree =
      (p.leadingCoeff / q.leadingCoeff) * w * a ^ q.natDegree := by
  have hid : transform φ a p * q * X ^ m =
      p * transform φ a q * C w * X ^ n := by
    apply (transcendental_iff_injective.mp ht')
    simpa only [map_mul, map_pow, aeval_C, aeval_X, transform_aeval hφ ht] using he
  have hdeg := congrArg natDegree hid
  have hp' := transform_ne φ ha hp
  have hq' := transform_ne φ ha hq
  have hw' : C w ≠ 0 := C_ne_zero.mpr hw
  rw [natDegree_mul (mul_ne_zero hp' hq) (pow_ne_zero _ X_ne_zero),
    natDegree_mul (mul_ne_zero (mul_ne_zero hp hq') hw') (pow_ne_zero _ X_ne_zero),
    natDegree_mul hp' hq, natDegree_mul (mul_ne_zero hp hq') hw', natDegree_mul hp hq',
    transform_natDegree φ ha, transform_natDegree φ ha, natDegree_X_pow, natDegree_X_pow,
    natDegree_C] at hdeg
  refine ⟨by omega, ?_⟩
  have hlead := congrArg leadingCoeff hid
  simp only [leadingCoeff_mul, transform_leadingCoeff φ ha, leadingCoeff_X_pow,
    leadingCoeff_C, mul_one] at hlead
  have hq0 := leadingCoeff_ne_zero.mpr hq
  have hqφ : φ q.leadingCoeff ≠ 0 := (map_ne_zero φ).mpr hq0
  rw [map_div₀]
  field_simp
  convert hlead using 1
  ring

end K55.Laurent
