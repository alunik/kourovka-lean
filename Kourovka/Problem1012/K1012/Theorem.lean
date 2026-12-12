import K1012.Counting
import K1012.Fractions
import K1012.Model
import K1012.Code
import K1012.Sections
import K1012.Orbit

/-! Grigorchuk, Kourovka Notebook 10.12, also Problem 5(b) of arXiv:2611.16279.
The two closures of the same finite alphabet are the positive semigroup
and its group of left fractions. Identity padding makes powers into balls. -/
open scoped Classical Pointwise

namespace K1012

theorem positive_bound (A : Tower) (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ n : ℕ, (alphabet A ^ n).card ^ k ≤ 2 ^ (2*n+C) := by
  have h : Bridge A k :=
    fun i p p' hs ht hc => push A i p p' k (decompose A i p p' hs ht) hc
  obtain ⟨T,ht⟩ := terminal k hk
  exact upper_of_code A k hk (schedule h T (ht A))

/-- Exponential growth is possible in the group of left quotients of a
finitely generated cancellative semigroup of subexponential growth. -/
theorem kourovka_10_12 :
    ∃ (G : Type) (_ : Group G) (A : Finset G),
      1 ∈ A ∧
      (∀ g ∈ Subgroup.closure (A : Set G),
        ∃ a ∈ Submonoid.closure (A : Set G),
        ∃ b ∈ Submonoid.closure (A : Set G), g = a⁻¹ * b) ∧
      (∀ k : ℕ, 0 < k → ∃ C : ℕ, ∀ n : ℕ,
        (A ^ n).card ^ k ≤ 2 ^ (2 * n + C)) ∧
      (∀ n : ℕ, 2 ^ n ≤ ((A ∪ A⁻¹) ^ (4 * n)).card) := by
  have h1 : (1 : Perm) ∈ alphabet model := by simp [alphabet]
  exact ⟨Perm, inferInstance, alphabet model, h1,
    fractions _ h1 (positive_bound model), positive_bound model, lower model⟩

end K1012
