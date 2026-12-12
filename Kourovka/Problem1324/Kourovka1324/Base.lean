import Mathlib

open Filter Topology Set
noncomputable section
namespace K1324
universe u
variable (G : Type u) [Group G] [TopologicalSpace G]

def Few : Prop := {p : Ultrafilter G | (p : Filter G) ≤ 𝓝 (1 : G)}.Finite

def Central : Prop := ∀ t : G, ∀ᶠ v in 𝓝 (1 : G), t * v = v * t

def Goal : Prop := ∃ H : Subgroup G, IsOpen (H : Set G) ∧
  (H : Set G).Countable ∧ ∀ x ∈ H, x * x = 1

def AllSq : Prop := ∀ᶠ x in 𝓝 (1 : G), x * x = 1

def HasCode : Prop := ∃ c : G → List Bool, c 1 = [] ∧
  (∀ x, c x = [] ↔ x * x = 1) ∧
  (∀ x, c x⁻¹ = (c x).map Bool.not) ∧
  (∀ x, ∀ᶠ y in 𝓝 (1 : G), c (x * y) = c x ++ c y)

variable {G}
def Expanded (s : Set G) : Prop := ∃ U : G → Set G,
  (∀ x ∈ s, IsOpen (U x) ∧ x ∈ U x) ∧
  ∀ z : G, ∃ V ∈ 𝓝 z, ∀ x ∈ s, ∀ y ∈ s,
    (V ∩ U x).Nonempty → (V ∩ U y).Nonempty → x = y

def Covered (s : Set G) : Prop :=
  ∃ D : ℕ → Set G, (∀ n, Expanded (D n)) ∧ ∀ x ∈ s, ∃ n, x ∈ D n

def Pseudo (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∃ U : ℕ → Set G, (∀ n, U n ∈ 𝓝 (1 : G)) ∧ ∀ x, (∀ n, x ∈ U n) → x = 1

variable (G) (I : Type u) [LinearOrder I] [OrderBot I]

structure Ranks (B : Subgroup G) where
  r : G → I
  base : ∀ x, r x = ⊥ ↔ x ∈ B
  inv : ∀ x, r x⁻¹ = r x
  mul : ∀ x y, r (x * y) ≤ max (r x) (r y)
  small : ∀ a : I, ∀ᶠ x in 𝓝 (1 : G), r x ≤ a → x ∈ B

variable {G I} {B : Subgroup G}

structure Words (R : Ranks G I B) where
  n : I → G → ℕ
  cut : ℕ → G → G
  zero : ∀ a x, n a x = 0 ↔ R.r x ≤ a
  mono : ∀ {a b}, a ≤ b → ∀ x, n b x ≤ n a x
  tail_mem : ∀ a x, R.r ((cut (n a x) x)⁻¹ * x) ≤ a
  keep : ∀ a x h, R.r h ≤ a → n a (x * h) = n a x ∧
    cut (n a x) (x * h) = cut (n a x) x
  consistent : ∀ d x y, 0 < d → d ≤ n ⊥ x → d ≤ n ⊥ y →
    cut d x = cut d y → R.r x = R.r y ∧ R.r (x⁻¹ * y) < R.r x

def Growth (R : Ranks G I B) : Prop :=
  ∃ F : G → ℕ, ∀ (a : I) (i : ℕ), ∀ᶠ v in 𝓝 (1 : G),
    v ∉ B → a < R.r v ∧ ∀ h, R.r h ≤ a → i < F (v * h)

end K1324
