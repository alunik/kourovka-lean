import K2179.Charts
import K2179.Barriers

namespace K2179.Barriers
open K2179.Charts Set

/-- Simultaneous dyadic cut corrections for an arbitrary number of iterations,
with both interpolation pieces and independence from all active parameters. -/
theorem Setup.dyadic_corrections {α ι P κ : Type*} {T : ι → Tile}
    {A : (ι → P) → α → Line} {w : List α} {base : ι → P} {M H L D : ℝ}
    (u : Setup T A w base M H L D) (n : ℕ)
    (c : κ → ℝ) (sep : Spaced (fun j => around (c j) u.radius_pos) 0)
    (far : ∀ j i, ∀ y ∈ (T i).carrier, 2 * D < |y - c j|)
    (hc : ∀ j, c j ∈ dyad) (hd : D ∈ dyad)
    (letters : ∀ i ∈ w, ∀ y, A base i y ∈ dyad ↔ y ∈ dyad) :
    ∃ J : Line, (∀ j y, |y - c j| ≤ D → J y = (eval (A base) w ^ n) y) ∧
      (∀ y, (∀ j, 3 * D ≤ |y - c j|) → J y = y) ∧
      (∀ s j y, |y - c j| ≤ D → corrected J (eval (A s) w) n y = y) ∧
      (∀ y, J y ∈ dyad ↔ y ∈ dyad) ∧
      (∀ j, ∃ l r : Line, TwoPieces l ∧ TwoPieces r ∧
        (∀ y ∈ Icc (c j - 3 * D) (c j - D), J y = l y) ∧
        (∀ y ∈ Icc (c j + D) (c j + 3 * D), J y = r y)) :=
  u.subring_corrections n c sep far dyad TwoPieces hc hd letters
    interpolate TwoPieces.preserves

#print axioms Setup.dyadic_corrections
end K2179.Barriers
