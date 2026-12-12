import Mathlib

/-! The interface between the colored-interval conjugacy argument and
the assembly of the two layers of the conjugator. -/
namespace K2180.Transport

/-- A conjugacy on one closed gap. The image of each input remains in
the same gap, including at both endpoints. -/
def GapMatch (f g : ℝ ≃o ℝ) (a b c d : ℝ) : Prop :=
  ∃ F : Set.Icc a b ≃o Set.Icc c d, ∀ x : Set.Icc a b,
    ∃ y : Set.Icc a b, f x = (y : ℝ) ∧ g (F x) = (F y : ℝ)

end K2180.Transport
