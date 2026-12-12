import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic

set_option autoImplicit false
noncomputable section
namespace Tolstykh
open FreeGroup
universe u
abbrev AutF (X : Type u) := MulAut (FreeGroup X)
abbrev Grid (X : Type u) := (X × ℤ) ⊕ X

def LargeFix {X : Type u} (h : AutF X) : Prop :=
  Nonempty (X ↪ {x : X // h (of x) = of x})

variable {X : Type u}

theorem some_foot (w : FreeGroup X) :
    ∃ S : Finset X, ∀ f g : FreeGroup X →* FreeGroup X,
    (∀ x ∈ S, f (of x) = g (of x)) → f w = g w := by
  classical
  induction w using FreeGroup.induction_on with
  | one => exact ⟨∅, fun f g _ => by simp⟩
  | of x => exact ⟨{x}, fun f g h => h x (by simp)⟩
  | inv_of x _ => exact ⟨{x}, fun f g h => by rw [f.map_inv, g.map_inv, h x (by simp)]⟩
  | mul a b ha hb =>
    obtain ⟨S, hS⟩ := ha
    obtain ⟨T, hT⟩ := hb
    exact ⟨S ∪ T, fun f g h => by
      rw [f.map_mul, g.map_mul, hS f g (fun x hx => h x (Finset.mem_union_left _ hx)),
        hT f g (fun x hx => h x (Finset.mem_union_right _ hx))]⟩

def foot (w : FreeGroup X) : Finset X := (some_foot w).choose

theorem foot_eq (w : FreeGroup X) (f g : FreeGroup X →* FreeGroup X)
    (h : ∀ x ∈ foot w, f (of x) = g (of x)) : f w = g w :=
  (some_foot w).choose_spec f g h
end Tolstykh
