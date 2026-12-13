import Mathlib

/-! A vertex of depth n is a length-n prefix of an infinite path. Equality of
prefixes describes the levels and their truncation maps simultaneously. -/
namespace K21116
noncomputable section
open scoped Classical
abbrev Path (X : ℕ → Type) := ∀ i, X i
abbrev Perm (X : ℕ → Type) := Equiv.Perm (Path X)
variable {X : ℕ → Type}
def Same (n : ℕ) (x y : Path X) : Prop := ∀ i, i < n → x i = y i
def Preserves (p : Perm X) : Prop := ∀ n x y, Same n (p x) (p y) ↔ Same n x y
def Local (f : Path X → ℝ) : Prop := ∃ n, ∀ x y, Same n x y → f x = f y
def rigidLevel (G : Subgroup (Perm X)) (n : ℕ) : Subgroup G :=
  Subgroup.closure {g : G | ∃ x : Path X, ∀ y, ¬ Same n x y → g.val y = y}
structure Branch (G : Subgroup (Perm X)) : Prop where
  preserves : ∀ g : G, Preserves g.val
  transitive : ∀ (n : ℕ) (x y : Path X), ∃ g : G, Same n (g.val x) y
  rigid : ∀ n, (rigidLevel G n).FiniteIndex

def NonzeroH2 (G : Type) [Group G] : Prop :=
  ∃ c : G → G → ℝ, (∃ D : ℝ, ∀ g h, |c g h| ≤ D) ∧
    (∀ g h k, c g h + c (g * h) k = c h k + c g (h * k)) ∧
    ¬ ∃ b : G → ℝ, (∃ C : ℝ, ∀ g, |b g| ≤ C) ∧ ∀ g h, c g h = b g + b h - b (g * h)

abbrev F := FreeGroup Bool
abbrev Action (X : ℕ → Type) := ∀ i, F →* Equiv.Perm (X i)
def Model (ρ : Action X) (p : Perm X) : Prop :=
  ∃ n : ℕ, ∀ x : Path X, ∃ a : F, ∀ y : Path X, Same n x y →
    ∀ i : ℕ, n ≤ i → p y i = ρ i a (y i)
end
end K21116
