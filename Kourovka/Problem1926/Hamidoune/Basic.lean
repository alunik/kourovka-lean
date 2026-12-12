import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
namespace Hamidoune
open Finset
variable {G : Type*} [Group G] [DecidableEq G]

def supp (A B : Finset G) : Finset G := (A ×ˢ B).image (fun p => p.1 * p.2)
def rep (A B : Finset G) (z : G) : ℕ := ((A ×ˢ B).filter (fun p => p.1 * p.2 = z)).card
def outside (A B D : Finset G) : ℕ := ((A ×ˢ B).filter (fun p => p.1 * p.2 ∉ D)).card
def Bound (D : Finset G) (m : ℕ) : Prop :=
  ∀ (H : Subgroup G) (g : G), (∀ x ∈ H, g * x ∈ D) → Nat.card H ≤ m
def Mark (A B D : Finset G) : Prop := ∃ z, z ∉ D ∧ rep A B z = 1
def score (A B D : Finset G) : ℤ :=
  2 * ((A.card : ℤ) + B.card) - 2 * D.card - outside A B D
def rt (A : Finset G) (x : G) : Finset G := A.image (fun y => y * x)
def lt (B : Finset G) (x : G) : Finset G := B.image (fun y => x⁻¹ * y)

variable {A B D : Finset G} {x y z : G}

@[simp] theorem mem_supp : z ∈ supp A B ↔ ∃ a ∈ A, ∃ b ∈ B, a * b = z := by
  simp [supp, Prod.exists, and_assoc]

theorem mul_mem (ha : x ∈ A) (hb : y ∈ B) : x * y ∈ supp A B :=
  mem_supp.mpr ⟨x,ha,y,hb,rfl⟩

theorem rep_pos : 0 < rep A B z ↔ z ∈ supp A B := by
  simp [rep, Finset.card_pos, Finset.Nonempty, Prod.exists, and_assoc]

theorem supp_mono {A' B' : Finset G} (ha : A' ⊆ A) (hb : B' ⊆ B) :
    supp A' B' ⊆ supp A B := by
  intro z hz
  obtain ⟨a, h, b, k, rfl⟩ := mem_supp.mp hz
  exact mul_mem (ha h) (hb k)

@[simp] theorem mem_rt : y ∈ rt A x ↔ y * x⁻¹ ∈ A := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h
    simpa using ha
  · intro h
    exact mem_image.mpr ⟨_, h, by simp⟩

@[simp] theorem mem_lt : y ∈ lt B x ↔ x * y ∈ B := by
  simp [lt, inv_mul_eq_iff_eq_mul]

@[simp] theorem card_rt (A : Finset G) (x : G) : (rt A x).card = A.card :=
  Finset.card_image_of_injective _ (fun _ _ h => mul_right_cancel h)

@[simp] theorem card_lt (B : Finset G) (x : G) : (lt B x).card = B.card :=
  Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel h)

end Hamidoune
