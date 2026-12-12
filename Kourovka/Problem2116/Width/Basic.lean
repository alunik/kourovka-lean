import Mathlib.SetTheory.Cardinal.Free
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.Group

noncomputable section
namespace Width

abbrev F := FreeGroup ℕ
abbrev H := Equiv.Perm F
abbrev X := {x : ℕ → H // ∃ n, ∀ i, n < i → x i = 1}

def o : X := ⟨fun _ => 1, 0, fun _ _ => rfl⟩
def Low (n : ℕ) (x : X) : Prop := ∀ i, n < i → x.1 i = 1
def Agree (n : ℕ) (x y : X) : Prop := ∀ i, n < i → x.1 i = y.1 i

structure IsLen {A : Type} [Group A] (l : A → ℕ) : Prop where
  inv : ∀ a, l a⁻¹ = l a
  mul : ∀ a b, l (a * b) ≤ l a + l b

def Strong (A : Type) [Group A] : Prop :=
  ∀ l : A → ℕ, IsLen l → ∃ L, ∀ a, l a ≤ L

def Word {A : Type} [Group A] (S : Set A) (g : A) (n : ℕ) : Prop :=
  ∃ w : List A, (∀ a ∈ w, a ∈ S) ∧ w.prod = g ∧ w.length ≤ n

end Width
