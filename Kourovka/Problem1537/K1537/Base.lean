import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Finiteness
import Mathlib.Tactic.Group

namespace K1537
open Subgroup

def MC (G : Type*) [Group G] : Prop :=
  ∀ F : Set (Subgroup G), F.Nonempty →
    (∀ K ∈ F, ∃ s : Set G, K = centralizer s) →
    ∃ K ∈ F, ∀ J ∈ F, J ≤ K → K ≤ J

variable {G : Type*} [Group G]

def br (x y : G) : G := x⁻¹ * y⁻¹ * x * y

def Invar (X : Set G) : Prop := ∀ x ∈ X, ∀ g : G, g⁻¹ * x * g ∈ X

def Engel (X : Set G) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∃ n : ℕ, (fun a => br a y)^[n] x = 1

def LN (H : Subgroup G) : Prop :=
  ∀ s : Set G, s.Finite → s ⊆ H → Group.IsNilpotent (closure s)

def Hyper (H : Subgroup G) : Prop :=
  ∀ J : Subgroup G, J < H → ∃ x ∈ H, x ∉ J ∧ x ∈ normalizer (J : Set G) ∧
    ∀ y ∈ H, br x y ∈ J

def Gen (X : Set G) (H : Subgroup G) : Prop := closure (X ∩ (H : Set G)) = H

def Meets (X : Set G) (H I : Subgroup G) : Prop :=
  Gen X I ∧ I ≤ H ∧ LN I

def NilFin (X : Set G) : Prop :=
  ∀ s : Set G, s.Finite → s ⊆ X → Group.IsSolvable (closure s) → Group.IsNilpotent (closure s)

end K1537
