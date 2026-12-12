import Mathlib

/-! Countable chain data for conjugacy. The comparison colors refer
to actual points, and the middle condition merges adjacent fixed
points whenever the whole closed interval is fixed. -/
namespace K2180.Inflation
open Set

structure Vivid {X : Type} [LinearOrder X] (f : X ≃o X) : Prop where
  sides : ∀ (x : X) (c : Ordering),
    (∃ a : X, a < x ∧ cmp (f a) a = c) ∧ (∃ b : X, x < b ∧ cmp (f b) b = c)
  mixed : ∀ (x y : X), (∀ n : ℤ, (f ^ n) x < y) →
    (∃ w ∈ Icc x y, f w ≠ w) → ∀ c : Ordering,
      ∃ z : X, x < z ∧ z < y ∧ cmp (f z) z = c
  solid : ∀ x : X, f x = x →
    ∃ a b : X, a < x ∧ x < b ∧ ∀ z ∈ Ioo a b, f z = z

end K2180.Inflation
