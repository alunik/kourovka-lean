import Mathlib

set_option autoImplicit false
noncomputable section

namespace Conrad

abbrev J := ℕ → Bool
abbrev V (I : Type) := I →₀ ℚ
abbrev W (I : Type) := J →₀ V I
abbrev E (I : Type) := V I × W I

variable {I : Type}

def Integral (x : V I) : Prop := ∀ i, ∃ z : ℤ, x i = z

def OnGraph (T : J → V I →ₗ[ℚ] V I) (j : J) (s t : ℤ) (x : E I) : Prop :=
  ∃ v : V I, x.2 = Finsupp.single j v ∧ x.1 = s • T j v + t • v

def Stable (T : J → V I →ₗ[ℚ] V I) (G : AddSubgroup (E I)) : Prop :=
  (∀ i : I, (Finsupp.single i (1 : ℚ), (0 : W I)) ∈ G) ∧
  (∀ j : J, ∀ v : V I, ∃ m : ℕ, 0 < m ∧ ((0 : V I), Finsupp.single j (m • v)) ∈ G) ∧
  (∀ f : G → G, (∀ (n : ℕ) x, f (n • x) = n • f x) →
    (∀ x : G, x.val.2 = 0 → (f x).val.2 = 0) ∧
    ∀ (j : J) (s t : ℤ) (x : G), OnGraph T j s t x.val → OnGraph T j s t (f x).val)

def Hits (T : J → V I →ₗ[ℚ] V I) (x y : V I) : Prop :=
  ∃ (j : J) (n : ℕ), 0 < n ∧ T j x = n • y

end Conrad
