import Mathlib

/-! Nonarchimedean gauges on a space over an abstract valued field. -/
noncomputable section
set_option autoImplicit false
namespace K55.Residue

structure Gauge {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (V : Type*) [AddCommGroup V] [Module K V] where
  toFun : V → ℝ
  nonneg : ∀ x, 0 ≤ toFun x
  zero_iff : ∀ x, toFun x = 0 ↔ x = 0
  add_le : ∀ x y, toFun (x + y) ≤ max (toFun x) (toFun y)
  smul : ∀ (a : K) x, toFun (a • x) = v a * toFun x

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {v : AbsoluteValue K ℝ}

instance : CoeFun (Gauge v V) (fun _ ↦ V → ℝ) := ⟨Gauge.toFun⟩

end K55.Residue
