import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Data.ZMod.Basic

namespace K20111

def RF (A : Type) [Group A] : Prop :=
  ∀ a : A, a ≠ 1 → ∃ N : Subgroup A, N.Normal ∧ N.FiniteIndex ∧ a ∉ N

def HJI (A : Type) [Group A] : Prop :=
  Infinite A ∧ ∀ H : Subgroup A, H.FiniteIndex →
    ∀ N : Subgroup H, N.Normal → N ≠ ⊥ → N.FiniteIndex

def SelfSimilar (A : Type) [Group A] : Prop :=
  ∃ act : A → List (ZMod 3) → List (ZMod 3),
    (∀ w, act 1 w = w) ∧
    (∀ g h w, act (g*h) w = act g (act h w)) ∧
    (∀ g, act g [] = []) ∧
    (∀ g a, ∃ b h, ∀ w, act g (a :: w) = b :: act h w) ∧
    (∀ g, (∀ w, act g w = w) → g = 1) ∧
    (∀ a b, ∃ g, act g [a] = [b])

universe u

def Nonlinear (A : Type) [Group A] : Prop :=
  ∀ (F : Type u) [Field F] (n : ℕ) (ρ : A →* Matrix.GeneralLinearGroup (Fin n) F),
    ¬ Function.Injective ρ

def Question : Prop := ∃ (A : Type) (_ : Group A), RF A ∧ HJI A ∧ SelfSimilar A ∧ Nonlinear.{u} A

end K20111
