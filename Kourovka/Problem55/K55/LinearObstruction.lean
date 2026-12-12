import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.NormNum

/-! Base of the Laurent-variable descent. -/
set_option autoImplicit false
namespace K55

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Nontrivial V]

/-- An integral power of two strictly larger than one cannot be the
scalar commutator of a pair of linear automorphisms in characteristic zero. -/
theorem linear_obstruction (P Q : V ≃ₗ[K] V) {e : ℕ} (he : 0 < e)
    (h : ∀ v, Q (P v) = (2 : K)^e • P (Q v)) : False := by
  have eq : Q.toLinearMap.comp P.toLinearMap =
      (2 : K)^e • (P.toLinearMap.comp Q.toLinearMap) := LinearMap.ext h
  have hd := congrArg LinearMap.det eq
  rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_comp, mul_comm _ (LinearMap.det P.toLinearMap)] at hd
  have hn : LinearMap.det P.toLinearMap * LinearMap.det Q.toLinearMap ≠ 0 :=
    mul_ne_zero P.isUnit_det'.ne_zero Q.isUnit_det'.ne_zero
  have hpow : ((2 : K)^e)^Module.finrank K V = 1 :=
    mul_right_cancel₀ hn (hd.symm.trans (one_mul _).symm)
  rw [← pow_mul] at hpow
  have heq : (2 : ℕ)^(e * Module.finrank K V) = 1 := by exact_mod_cast hpow
  have hp : 0 < e * Module.finrank K V := Nat.mul_pos he Module.finrank_pos
  exact (ne_of_gt (one_lt_pow₀ (show (1 : ℕ) < 2 by decide) hp.ne')) heq

end K55
