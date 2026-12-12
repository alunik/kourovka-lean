import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Defs

set_option autoImplicit false
universe u
namespace Mader

abbrev Op (A : Type u) [AddCommGroup A] := A →+ A
abbrev Seq (A : Type u) [AddCommGroup A] := ℕ → Op A
abbrev Map (A : Type u) [AddCommGroup A] := Seq A →+ A

variable {A : Type u} [AddCommGroup A]

def Primary (p : ℕ) (A : Type u) [AddCommGroup A] : Prop :=
  ∀ a : A, ∃ n : ℕ, (p ^ n) • a = 0

def Equivariant (h : Map A) : Prop :=
  ∀ (g : Op A) (x : Seq A), h (fun i => g.comp (x i)) = g (h x)

def Tail (n : ℕ) (x : Seq A) : Prop := ∀ i, i < n → x i = 0
def KillsTail (h : Map A) : Prop := ∃ n : ℕ, ∀ x, Tail n x → h x = 0
def EndoSlender (A : Type u) [AddCommGroup A] : Prop :=
  ∀ h : Map A, Equivariant h → KillsTail h

def SocleSlender (p : ℕ) (A : Type u) [AddCommGroup A] : Prop :=
  ∀ h : Map A, Equivariant h → (∀ x, p • h x = 0) → KillsTail h

def CompleteChain (p : ℕ) (A : Type u) [AddCommGroup A] : Prop :=
  ∃ B : ℕ → AddSubgroup A,
    (∀ n, ∃ b ∈ B n, b ≠ 0) ∧
    (∀ n, B (n+1) ≤ B n) ∧
    (∀ n, ∀ b ∈ B n, p • b = 0) ∧
    (∀ n, ∀ g : Op A, ∀ b ∈ B n, g b ∈ B n) ∧
    (∀ a : A, (∀ n, a ∈ B n) → a = 0) ∧
    (∀ b : ℕ → A, (∀ n, b n ∈ B n) →
      ∃ z : ℕ → A, (∀ n, z n ∈ B n) ∧ ∀ n, z n = b n + z (n+1))

def LayerZero (p : ℕ) (f : Op A) : Prop :=
  (∀ a, p • a = 0 → f a = 0) ∧ ∀ a, ∃ b, f a = p • b

def row {I : Type u} : List (I × Op A) → (I → A) → A
  | [], _ => 0
  | (i,g) :: l, x => g (x i) + row l x

def opRow {I : Type u} : List (I × Op A) → (I → Op A) → Op A
  | [], _ => 0
  | (i,g) :: l, x => g.comp (x i) + opRow l x

def PowerTest (p : ℕ) (A : Type u) [AddCommGroup A] : Prop :=
  ∃ (I J : Type u) (d : I) (T : J → List (I × Op A)) (s : ℕ → I → Op A),
    (∀ y : I → A, (∀ i, p • y i = 0) → (∀ j, row (T j) y = 0) → ∀ i, y i = 0) ∧
    (∀ n, LayerZero p (s n d - AddMonoidHom.id A)) ∧
    (∀ j, ∃ N : ℕ, ∀ n ≥ N, LayerZero p (opRow (T j) (s n)))

def Common (p : ℕ) (A : Type u) [AddCommGroup A] : Prop :=
  ∃ (h : Map A) (a : A), Equivariant h ∧ (∀ x, p • h x = 0) ∧
    a ≠ 0 ∧ ∀ n, ∃ x, Tail n x ∧ h x = a

end Mader
