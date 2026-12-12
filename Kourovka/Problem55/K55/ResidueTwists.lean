import K55.ArrayData

/-! The scalar hypotheses for a family of twists. -/

set_option autoImplicit false
namespace K55

structure Twists {K : Type} [Field K] (R : Subring K) (α β : K ≃+* K)
    (c e : ℕ → K) (A : Set ℕ) : Prop where
  cunit : ∀ n ∈ A, c n ≠ 0 ∧ c n ∈ R ∧ (c n)⁻¹ ∈ R
  eunit : ∀ n ∈ A, e n ≠ 0 ∧ e n ∈ R ∧ (e n)⁻¹ ∈ R
  cocycle : ∀ n ∈ A, β (c n) * e n = α (e n) * c n

end K55
