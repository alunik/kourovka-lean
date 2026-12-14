import K1417.Base
namespace K1417
abbrev Letter := ℕ × Bool
variable {G : Type} [Group G]

def value {M : Type} [Monoid M] (a : Letter → M) (w : List Letter) : M :=
  (w.map a).prod

def Presents (a : Letter → G) : Prop :=
  Function.Surjective (value a) ∧
    ∀ (M : Type) [Monoid M] (b : Letter → M),
      (∀ w : List Letter, w.length ≤ 30 → value a w = 1 → value b w = 1) →
      ∀ u v : List Letter, value a u = value a v → value b u = value b v

def Essential (a : Letter → G) : Prop :=
  ∀ l : Letter, ∃ (p : ℕ) (q : G →* Multiplicative ℤ),
    (p = 2 ∨ p = 3) ∧ ¬ (p : ℤ) ∣ (q (a l)).toAdd ∧
    ∀ k : Letter, k ≠ l → (p : ℤ) ∣ (q (a k)).toAdd

def letters (s c : ℕ → G) : Letter → G
  | (j, false) => (s j ^ 2)⁻¹ * c j
  | (j, true) => (c j)⁻¹ * s j ^ 3

def payloads (χ : ℕ → G →* Multiplicative ℤ) : Set G :=
  {g | (∀ j : ℕ, χ (j+2) g = 1) ∧ (χ 0 g = 1 ∨ χ 1 g = 1)}

def Answer (n : ℕ) : Prop :=
  ∃ (χ : ℕ → K n →* Multiplicative ℤ) (t : ℕ → K n),
    (∀ g, Set.Finite {i | χ i g ≠ 1}) ∧
    (∀ i j, χ i (t j) = if i = j then Multiplicative.ofAdd 1 else 1) ∧
    (∀ j, (t j).val (X n) = X n * tailWord n j) ∧
    (∀ j (i : Fin (n+3)), i.val ≠ 0 → (t j).val (FreeGroup.of i) = FreeGroup.of i) ∧
    (∃ c : ℕ → K n, Set.range c = payloads χ) ∧
    ∀ c : ℕ → K n, Set.range c = payloads χ →
      Presents (letters (fun j => t (j+2)) c) ∧ Essential (letters (fun j => t (j+2)) c)

end K1417
