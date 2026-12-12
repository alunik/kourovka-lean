import Poizat.Basic

open Filter Set
namespace Poizat
noncomputable section
open scoped Classical

abbrev Blocks (G : Type*) := Ultrafilter (Finset G)
abbrev Tests (G : Type*) := ℕ → Set (Blocks G)
variable {G : Type*}

def joinU (U V : Blocks G) : Blocks G :=
  U.bind (fun s => Ultrafilter.map (fun t => s ∪ t) V)

theorem ev_join {U V : Blocks G} {P : Finset G → Prop} :
    (∀ᶠ s in (joinU U V : Filter (Finset G)), P s) ↔
      ∀ᶠ s in (U : Filter (Finset G)), ∀ᶠ t in (V : Filter (Finset G)), P (s ∪ t) := Iff.rfl

def Covers (T : Tests G) (k : ℕ) (Q : Blocks G) : Prop :=
  ∀ r ≤ k, ∀ P : Finset G → Prop,
  (∀ U ∈ T r, ∀ᶠ t in (U : Filter (Finset G)), P t) →
  ∀ᶠ s in (Q : Filter (Finset G)), ∀ t ⊆ s, t.card ≤ r → P t

structure System [Group G] (F : Set G) (T : Tests G) : Prop where
  fin : ∀ r, (T r).Finite
  bound : ∀ r, ∀ U ∈ T r, ∀ᶠ t in (U : Filter (Finset G)), t.card ≤ r
  zero : (pure ∅ : Ultrafilter (Finset G)) ∈ T 0
  prod : ∀ a b, ∀ U ∈ T a, ∀ V ∈ T b, joinU U V ∈ T (a+b)
  realize : ∀ k : ℕ, ∀ g : G, ∀ D : Finset G, ∃ Q : Blocks G, Covers T k Q ∧
    ∀ᶠ (s : Finset G) in (Q : Filter (Finset G)), g ∈ Subgroup.closure (F ∪ (↑s : Set G)) ∧ ¬s ⊆ D

end
end Poizat
