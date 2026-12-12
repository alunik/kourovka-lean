import K55.Example
import Mathlib

/-! Semilinear operators and a family of twisted arrays over a stable spanning module. -/

namespace K55

structure ArrayData {K : Type} [Field K] (R : Subring K) (α β : K ≃+* K)
    (m : ℕ) (q : K) (c e : ℕ → K) (A : Set ℕ)
    (V : Type) [AddCommGroup V] [Module K V] where
  M : Submodule R V
  P : V ≃+ V
  Q : V ≃+ V
  w : ℕ → H → V
  fg : M.FG
  span : Submodule.span K (M : Set V) = ⊤
  stableP : ∀ x, P x ∈ M ↔ x ∈ M
  stableQ : ∀ x, Q x ∈ M ↔ x ∈ M
  semiP : ∀ (a : K) x, P (a • x) = α a • P x
  semiQ : ∀ (a : K) x, Q (a • x) = β a • Q x
  comm : ∀ x, Q (P x) = q • P (Q x)
  survives : ∀ n ∈ A, ∃ h, w n h ≠ 0
  xeq : ∀ n ∈ A, ∀ h, w n (H.X^m * h) = c n • P (w n h)
  yeq : ∀ n ∈ A, ∀ h, w n (H.Y^m * h) = e n • Q (w n h)
  zeq : ∀ n ∈ A, ∀ h, w n (H.Z * h) = (2:K) • w n h
  triangle : ∀ n ∈ A, ∀ h, w n h =
    w n (h * (H.τ^n) H.X) + w n (h * (H.τ^n) H.Y)

namespace ArrayData

variable {K : Type} [Field K] {R : Subring K} {α β : K ≃+* K}
  {m : ℕ} {q : K} {c e : ℕ → K} {A : Set ℕ}
  {V : Type} [AddCommGroup V] [Module K V]

def Simple (D : ArrayData R α β m q c e A V) : Prop :=
  ∀ U : Submodule K V, (∀ x ∈ U, D.P x ∈ U) → (∀ x ∈ U, D.Q x ∈ U) →
    U = ⊥ ∨ U = ⊤

end ArrayData
end K55
