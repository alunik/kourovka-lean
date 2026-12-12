import K2014.Laws

namespace K2014
abbrev Edge := { p : ℕ × ℕ // p.1 < p.2 }
def side (i : ℕ) : Bool := decide (i % 2 = 1)
def Cross (e : Edge) : Prop := side e.val.1 ≠ side e.val.2

variable {A : Type} [Group A]
def rel (s : ℕ → A) (u : Edge → A) (e : Edge) : A :=
  (u e) ^ 3 * (cm (s e.val.1) (s e.val.2))⁻¹

structure Raw (s : ℕ → A) (u : Edge → A) : Prop where
  laws : Laws A
  cube : ∀ i, s i ^ 3 = 1
  gen : Subgroup.closure (Set.range s ∪ Set.range u) = ⊤
  lift : ∀ {H : Type} [Group H], Laws H → ∀ (a : ℕ → H) (b : Edge → H),
    (∀ i, a i ^ 3 = 1) → ∃ φ : A →* H, (∀ i, φ (s i) = a i) ∧ (∀ e, φ (u e) = b e)

structure Presented (s : ℕ → A) (u : Edge → A) : Prop where
  laws : Laws A
  cube : ∀ i, s i ^ 3 = 1
  edge : ∀ e : Edge, u e ^ 3 = cm (s e.val.1) (s e.val.2)
  gen : Subgroup.closure (Set.range s ∪ Set.range u) = ⊤
  lift : ∀ {H : Type} [Group H], Laws H → ∀ (a : ℕ → H) (b : Edge → H),
    (∀ i, a i ^ 3 = 1) → (∀ e : Edge, b e ^ 3 = cm (a e.val.1) (a e.val.2)) →
    ∃ φ : A →* H, (∀ i, φ (s i) = a i) ∧ (∀ e, φ (u e) = b e)

def innerLetters (s : ℕ → A) (u : Edge → A) : Subgroup A :=
  Subgroup.closure (Set.range s ∪ u '' {e | ¬ Cross e})

end K2014
