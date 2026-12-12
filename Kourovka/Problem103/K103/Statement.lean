import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Anashin's question, Kourovka 10.3

A basis uses a set of coefficient names and countably many variables.
Its models are plain groups. All coefficient names are interpreted together.
-/
set_option autoImplicit false

noncomputable section
universe u
namespace K103

abbrev Word (Y : Type u) := FreeGroup (Y ⊕ ℕ)
abbrev Basis (Y : Type u) := Set (Word Y)

variable {Y Z G : Type u}

def coeff (y : Y) : Word Y := FreeGroup.of (.inl y)
def varX (i : ℕ) : Word Y := FreeGroup.of (.inr i)

def evaluate [Group G] (c : Y → G) (v : ℕ → G) : Word Y →* G :=
  FreeGroup.lift (Sum.elim c v)

/-- The semantics forget the assignment of constants. -/
def Models (B : Basis Y) (H : Type u) [Group H] : Prop :=
  ∃ c : Y → H, ∀ v : ℕ → H, ∀ b ∈ B, evaluate c v b = 1

def HasNontrivial (B : Basis Y) : Prop :=
  ∃ (H : Type u) (_ : Group H), Nontrivial H ∧ Models B H

def Included (B : Basis Y) (D : Basis Z) : Prop :=
  ∀ (H : Type u) [Group H], Models B H → Models D H

/-- Every nontrivial mixed subclass, over any coefficient alphabet, is the whole class. -/
def Minimal (B : Basis Y) : Prop :=
  HasNontrivial B ∧
  ∀ (T : Type u) (D : Basis T), HasNontrivial D → Included D B → Included B D

/-- All word instances, fixing the coefficient letters. -/
def instances (B : Basis Y) : Set (Word Y) :=
  {w | ∃ b ∈ B, ∃ v : ℕ → Word Y, evaluate coeff v b = w}

def Derives (B : Basis Y) (w : Word Y) : Prop :=
  w ∈ Subgroup.normalClosure (instances B)

def Consistent (B : Basis Y) : Prop := ¬ Derives B (varX 0)

/-- Old and new coefficient names are tagged separately. Variables are shared. -/
def joint (B : Basis Y) (D : Basis Z) : Basis (Y ⊕ Z) :=
  evaluate (fun y => coeff (Sum.inl y)) varX '' B ∪
  evaluate (fun z => coeff (Sum.inr z)) varX '' D

def embed : FreeGroup Y →* Word Y := FreeGroup.lift coeff

/-- Substitution terms are in the free group on coefficients alone. -/
def WordSolution (B : Basis Y) (D : Basis Z) : Prop :=
  ∃ s : Z → FreeGroup Y, ∀ d ∈ D, Derives B (evaluate (fun z => embed (s z)) varX d)

def FiniteObstruction (B : Basis Y) : Prop :=
  ∀ (T : Type u) (D : Basis T), D.Finite → ¬ WordSolution B D → Derives (joint B D) (varX 0)

def Compact (B : Basis Y) : Prop :=
  ∀ (T : Type u) (D : Basis T),
    (∀ E : Basis T, E ⊆ D → E.Finite → WordSolution B E) → WordSolution B D

def Criterion (B : Basis Y) : Prop :=
  Consistent B ∧ FiniteObstruction B ∧ Compact B

def Answer : Prop :=
  ∀ (T : Type u) (B : Basis T), Minimal B ↔ Criterion B

end K103
