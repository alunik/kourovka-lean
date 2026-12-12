import Width.GroupWords
import Width.Sym
import Width.Stabilizer
import Width.Positive

/-! # Kourovka 21.16

The same group has bounded diameter for every group generating set
and unbounded directed diameter for a specific monoid generating set.
The empty product is allowed, and each list is read in product order. -/

namespace Width

theorem kourovka_21_16 :
    ∃ (A : Type) (_ : Group A),
      ((∀ S : Set A,
          (∀ g : A, ∃ w : List A, (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧ w.prod = g) →
          ∃ n : ℕ, ∀ g : A, ∃ w : List A,
            (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧ w.prod = g ∧ w.length ≤ n) ∧
       ∃ S : Set A,
          (∀ g : A, ∃ w : List A, (∀ a ∈ w, a ∈ S) ∧ w.prod = g) ∧
          ∀ n : ℕ, ∃ g : A, ¬ ∃ w : List A,
            (∀ a ∈ w, a ∈ S) ∧ w.prod = g ∧ w.length ≤ n) := by
  refine ⟨G, inferInstance, symmetric_width (stab_bound sym_strong), ?_⟩
  obtain ⟨S, hgen, hlong⟩ := positive factor
  refine ⟨S, ?_, hlong⟩
  intro g
  obtain ⟨_, w, hw, he, _⟩ := hgen g
  exact ⟨w, hw, he⟩

end Width
