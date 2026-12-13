import Mathlib

/-! Definitions for Kourovka Notebook 6.1. The directed families are the
concrete model of limits of finite groups with injective transitions. -/

namespace K61

universe u
variable {G : Type u} [Group G]

def LocFin (G : Type u) [Group G] : Prop :=
  ∀ s : Set G, s.Finite → (Subgroup.closure s : Set G).Finite

def Weak (G : Type u) [Group G] : Prop :=
  ∀ L : Subgroup G, L ≠ ⊤ → ∀ x ∈ L,
    Subgroup.centralizer (Subgroup.centralizer ({x} : Set G) : Set G) ≤ L

def Diag (H K : Subgroup G) : Prop :=
  H ≤ K ∧ ∀ x : H, ∃ t : Option H → K, t none = 1 ∧
    ∀ h : H, ((h : G) ∈ Subgroup.zpowers (x : G) ↔
      ∃ y : H, ∀ i, (h : G) = (t i : G) * (y : G) * (t i : G)⁻¹)

def Sep (H K : Subgroup G) : Prop :=
  H ≤ K ∧ ∀ x h : H, (h : G) ∉ Subgroup.zpowers (x : G) →
    ∃ k : K, Commute (x : G) (k : G) ∧ ¬ Commute (h : G) (k : G)

def Cover (D : Set (Subgroup G)) : Prop :=
  (∀ H ∈ D, (H : Set G).Finite) ∧
  (∀ g : G, ∃ H ∈ D, g ∈ H) ∧
  (∀ H ∈ D, ∀ K ∈ D, ∃ L ∈ D, H ≤ L ∧ K ≤ L)

def Admissible (D : Set (Subgroup G)) : Prop :=
  Cover D ∧ ∀ H ∈ D, ∃ K ∈ D, Diag H K

end K61
