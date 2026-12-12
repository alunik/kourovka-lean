import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Nat.Find

/-! Passing from bounded symmetric subadditive functions to finite group word width. -/

set_option autoImplicit false
namespace Bergman

universe u

/-- Every generating set has bounded word length when all symmetric subadditive
natural-valued functions are bounded. Letters and their inverses are allowed. -/
theorem width_of_bounded {G : Type u} [Group G]
    (bound : ∀ L : G → ℕ, (∀ p, L p⁻¹ = L p) →
      (∀ p q, L (p * q) ≤ L p + L q) → ∃ b : ℕ, ∀ p, L p ≤ b)
    (S : Set G) (hS : Subgroup.closure S = ⊤) :
    ∃ N : ℕ, ∀ f : G, ∃ w : List G,
      w.length ≤ N ∧ (∀ g ∈ w, g ∈ S ∨ g⁻¹ ∈ S) ∧ w.prod = f := by
  classical
  let W (f : G) (n : ℕ) := ∃ w : List G,
    w.length = n ∧ (∀ g ∈ w, g ∈ S ∨ g⁻¹ ∈ S) ∧ w.prod = f
  have invert {f : G} {n : ℕ} (hf : W f n) : W f⁻¹ n := by
    obtain ⟨w, rfl, hw, rfl⟩ := hf
    refine ⟨(w.map fun g => g⁻¹).reverse, by simp, ?_, (List.prod_inv_reverse w).symm⟩
    intro g hg
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg)
    simpa only [inv_inv] using (hw x hx).symm
  have append {p q : G} {m n : ℕ} (hp : W p m) (hq : W q n) : W (p * q) (m + n) := by
    obtain ⟨v, rfl, hv, rfl⟩ := hp
    obtain ⟨w, rfl, hw, rfl⟩ := hq
    refine ⟨v ++ w, List.length_append, ?_, List.prod_append⟩
    intro g hg
    exact (List.mem_append.mp hg).elim (hv g) (hw g)
  have represent (f : G) : ∃ n, W f n := by
    have hf : f ∈ Subgroup.closure S := by rw [hS]; trivial
    induction hf using Subgroup.closure_induction with
    | mem x hx =>
      refine ⟨1, [x], rfl, ?_, by simp⟩
      intro g hg
      exact Or.inl ((List.mem_singleton.mp hg).symm ▸ hx)
    | one => exact ⟨0, [], rfl, by simp, rfl⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨m, hm⟩ := ihx
      obtain ⟨n, hn⟩ := ihy
      exact ⟨m + n, append hm hn⟩
    | inv x _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n, invert hn⟩
  let L (f : G) := Nat.find (represent f)
  have shortest (f : G) : W f (L f) := Nat.find_spec (represent f)
  have inv_le (f : G) : L f⁻¹ ≤ L f :=
    Nat.find_min' (represent f⁻¹) (invert (shortest f))
  have symmetric (f : G) : L f⁻¹ = L f :=
    Nat.le_antisymm (inv_le f) (by simpa only [inv_inv] using inv_le f⁻¹)
  have subadditive (p q : G) : L (p * q) ≤ L p + L q :=
    Nat.find_min' (represent (p * q)) (append (shortest p) (shortest q))
  obtain ⟨N, hN⟩ := bound L symmetric subadditive
  refine ⟨N, fun f => ?_⟩
  obtain ⟨w, hw, hs, hp⟩ := shortest f
  exact ⟨w, hw.le.trans (hN f), hs, hp⟩

end Bergman
