import Mathlib

open Set Topology
open scoped Pointwise
namespace Protasov

variable (G : Type*) [Group G] [TopologicalSpace G]

def LocalNil : Prop := ∀ H : Subgroup G, H.FG → Group.IsNilpotent H
def Small : Prop := ∀ H : Subgroup G, H.Normal → IsClosed (H : Set G) → H ≠ ⊤ → IsCompact (H : Set G)
def NoOpen : Prop := ¬ ∃ H : Subgroup G, H.Normal ∧ IsOpen (H : Set G) ∧ IsCompact (H : Set G)
def NoFinite : Prop := ∀ H : Subgroup G, IsOpen (H : Set G) → H.FiniteIndex → H = ⊤
def Exhaust : Prop := ∀ S : Set G, IsCompact S → ∃ U : Subgroup G,
    IsOpen (U : Set G) ∧ IsCompact (U : Set G) ∧ S ⊆ (U : Set G)
def Perf : Prop := Dense (commutator G : Set G)
def Rad : Set G := {x | ∃ K : Subgroup G, K.Normal ∧ IsCompact (K : Set G) ∧ x ∈ K}

variable {G}
def Good (K : Subgroup G) : Prop := K.Normal ∧ IsCompact (K : Set G)

/-- Finite unions of right cosets of proper open subgroups. -/
inductive Thin : Set G → Prop
  | empty : Thin ∅
  | coset (H : Subgroup G) (a : G) (ho : IsOpen (H : Set G)) (hn : H ≠ ⊤) :
      Thin {g : G | g * a⁻¹ ∈ H}
  | union {A B : Set G} (ha : Thin A) (hb : Thin B) : Thin (A ∪ B)

def Separates (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ K U : Subgroup G, Good K → IsOpen (U : Set G) →
    ∃ C : Set G, Thin C ∧ ∀ g : G, g ∉ C → ∀ x ∈ ⁅K,K⁆,
      ∃ z ∈ K, g * z * g⁻¹ ∈ U ∧ ∀ a ∈ K, a * (z * x⁻¹) * a⁻¹ ∈ U

def Isolates (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U : Subgroup G, IsOpen (U : Set G) → U ≠ ⊤ →
    ∀ s : ℕ, 0 < s → ∃ K : Subgroup G, Good K ∧ ∃ C : Set G, Thin C ∧
      ∀ g : G, (∀ i : ℕ, 1 ≤ i → i ≤ s → g^i ∉ C) →
        ∃ k ∈ K, k ∉ U ∧ ∀ i : ℕ, 1 ≤ i → i ≤ s → g^i * k * (g^i)⁻¹ ∈ U

end Protasov
