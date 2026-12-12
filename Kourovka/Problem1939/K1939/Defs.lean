import Mathlib
set_option autoImplicit false
open scoped commutatorElement
open Subgroup
namespace K1939

variable {G : Type} [Group G]

def TwoFive (G : Type) [Group G] : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p = 2 ∨ p = 5

def Super (G : Type) [Group G] : Prop :=
  ∀ D A : Subgroup G, D.Normal → A.Normal → D < A →
    ∃ M : Subgroup G, M.Normal ∧ D < M ∧ M ≤ A ∧ (D.relIndex M).Prime

def Fixes (A D : Subgroup G) (x : G) : Prop :=
  ∀ u ∈ A, ⁅x,u⁆ ∈ D

structure Slice (H A D : Subgroup G) : Prop where
  da : D ≤ A
  ah : A ≤ H
  na : H ≤ normalizer A
  nd : H ≤ normalizer D
  ab : ∀ x ∈ A, Fixes A D x
  five : ∀ x ∈ A, x ^ 5 ∈ D

structure Pattern (H A D : Subgroup G) : Prop where
  fourth : ∀ x ∈ H, Fixes A D (x ^ 4)
  pairs : ∀ x ∈ H, ∀ y ∈ H, Fixes A D ⁅x,y⁆ ∨
    (Fixes A D (⁅x,y⁆ * (x ^ 2)⁻¹) ∧ Fixes A D (⁅x,y⁆ * (y ^ 2)⁻¹))

def Quiet (H A D : Subgroup G) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, Fixes A D ⁅x,y⁆

def Good (G : Type) [Group G] : Prop :=
  ∀ H A D : Subgroup G, Slice H A D → Pattern H A D → Quiet H A D

def F (G : Type) [Group G] : Prop := TwoFive G ∧ Good G

def Critical (C : (G : Type) → [Group G] → Prop) (G : Type) [Group G] : Prop :=
  ¬ C G ∧ ∀ H : Subgroup G, H ≠ ⊤ → C H
end K1939
