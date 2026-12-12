import K937.Basic
import K937.ChainBase
namespace K937
variable {P : Type} [Group P] [TopologicalSpace P]

/-- Finite isometry groups linked via norms additive to increasing precision. -/
structure Tower (c : Chain P) where
  D : ℕ → DV
  A : ∀ n, Act (D n) (c.H n)
  r : ℕ → ℤ
  pos : ∀ n, n+1 ≤ r n
  mono : Monotone r
  N : ∀ n, (D (n+1)).K →*₀ (D n).K
  iso : ∀ n x, x ≠ 0 → (D n).v (N n x) = (D (n+1)).v x
  equiv : ∀ n g x, N n ((A (n+1)).ρ g x) = (A n).ρ (c.step n g) (N n x)
  approx : ∀ n x y, (D (n+1)).Ge x (-r n) → (D (n+1)).Ge y (-r n) →
    (D n).Ge (N n (x+y) - (N n x + N n y)) (r n)
  detect : ∀ n g, g ≠ 1 → ∃ x, (D n).Ge x 0 ∧ ¬(D n).Ge ((A n).ρ g x - x) (r n)
end K937
