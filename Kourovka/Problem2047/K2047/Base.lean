import Mathlib

noncomputable section
open Set MeasureTheory
namespace K2047
abbrev A := (Bool × Bool) ⊕ Fin 3
abbrev Symbol := (A × Bool) ⊕ Bool
abbrev Line := ℤ → Symbol
abbrev Bits := ℕ → Bool
abbrev X := Line ⊕ Bits
abbrev G := FreeGroup A
abbrev Gen := A → (X ≃ₜ X)
abbrev Act := G →* (X ≃ₜ X)
def L : Set X := Set.range Sum.inl
def B : Set X := Set.range Sum.inr
def C (b : Bool) : Set X := Sum.inr '' {x : Bits | x 0 = b}
def usable (x : Line) (i : ℤ) (a : A) (s : Bool) : Prop :=
  x i = .inl (a,s) ∧ x (i-1) ≠ .inl (a,!s) ∧ x (i+1) ≠ .inl (a,!s)
def follows (f : Gen) : Prop :=
  (∀ (a : A) (x : Line), usable x 0 a true →
    f a (.inl x) = .inl (fun i => x (i+1))) ∧
  (∀ (a : A) (x : Line), usable x (-1) a false →
    f a (.inl x) = .inl (fun i => x (i-1)))
def prep (c : Bool) (x : Bits) : Bits := fun i => Nat.casesOn i c x
def prefixes (f : Gen) : Prop :=
  (∀ b c : Bool, ∀ x : Bits, x 0 = b → f (.inl (b,c)) (.inr x) = .inr (prep c x)) ∧
  (∀ b c : Bool, (f (.inl (b,c))) ⁻¹' L = L)
def transfers (f : Gen) : Prop :=
  (∀ i : Fin 3, (f (.inr i)) ⁻¹' L ⊆ L ∪ C false) ∧
  (∀ x ∈ L, ∃ i : Fin 3, f (.inr i) x ∈ B) ∧
  (∀ i : Fin 3, ∀ x ∈ C true, f (.inr i) x = x)
def squeeze (ρ : Act) : Prop :=
  ∀ W : Set X, IsOpen W → W.Nonempty → W ⊆ B → ∀ b : Bool,
  ∃ g : G, ρ g ⁻¹' L = L ∧ MapsTo (ρ g) (C b) W
def concentrates (ρ : Act) : Prop :=
  ∀ μ : ProbabilityMeasure X, ∀ U : Set X, IsOpen U → U.Nonempty →
  ∀ ε : ℝ, 0 < ε → ∃ g : G, 1 - ε < (μ : Measure X).real (ρ g ⁻¹' U)
end K2047
