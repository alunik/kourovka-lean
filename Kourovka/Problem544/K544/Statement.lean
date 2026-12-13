import Mathlib

/-! A group variety is specified by its identities. A word represents the identity w = 1.
The group variables form a countably infinite alphabet. A valuation is the corresponding
homomorphism out of the free group. Lattice joins are intersections of theories. -/
namespace K544

abbrev Word := FreeGroup ℕ

def Law (G : Type) [Group G] (w : Word) : Prop :=
  ∀ f : Word →* G, f w = 1

def Models (V : Set Word) (G : Type) [Group G] : Prop :=
  ∀ w ∈ V, Law G w

/-- The theory contains all equational consequences of its words. -/
def IsTheory (V : Set Word) : Prop :=
  ∀ w : Word, (∀ (G : Type) [Group G], Models V G → Law G w) → w ∈ V

/-- Binary join-irreducibility in the lattice of varieties. -/
def Indecomposable (U : Set Word) : Prop :=
  ∀ B C : Set Word, IsTheory B → IsTheory C → B ∩ C = U → B = U ∨ C = U

/-- Ol'shanskii's question, allowing arbitrary sets of summands. -/
def Question : Prop :=
  ∀ V : Set Word, IsTheory V →
    ∃ S : Set (Set Word), (∀ U ∈ S, IsTheory U ∧ Indecomposable U) ∧
      ⋂₀ S = V ∧ ∀ U ∈ S, ⋂₀ (S \ {U}) ≠ V

end K544
