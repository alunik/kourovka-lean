import Mathlib.Topology.Algebra.Group.Compact
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Ultrafilter
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Order.Zorn

/-! The full Vietoris topology and two criteria internal to the ambient group. -/
set_option autoImplicit false
open Set
universe u
namespace K862

structure CN (G : Type u) [Group G] [TopologicalSpace G] where
  grp : Subgroup G
  normal : grp.Normal
  closed : IsClosed (grp : Set G)

variable {G : Type u} [Group G] [TopologicalSpace G]

def hit (U : Set G) : Set (CN G) := {K | ∃ x ∈ K.grp, x ∈ U}

def inside (U : Set G) : Set (CN G) := {K | (K.grp : Set G) ⊆ U}

def subbase (G : Type u) [Group G] [TopologicalSpace G] : Set (Set (CN G)) :=
  {B | ∃ U : Set G, IsOpen U ∧ (B = hit U ∨ B = inside U)}

instance eTopology : TopologicalSpace (CN G) := TopologicalSpace.generateFrom (subbase G)

def MinimumCondition (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ A : Set (CN G), A.Nonempty → (∀ K ∈ A, ¬ IsCompact (K.grp : Set G)) →
    ∃ H ∈ A, ∀ K ∈ A, ¬ K.grp < H.grp

def avoids (U : Set G) (x : G) : Prop :=
  ∀ y ∈ Subgroup.normalClosure ({x} : Set G), y ∉ U

def FiniteAvoidance (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U : Set G, IsOpen U → ∃ (C : Set G) (F : Finset (CN G)), IsCompact C ∧
    (∀ K ∈ F, K ∉ hit U) ∧ (∀ x : G, avoids U x → x ∉ C → ∃ K ∈ F, x ∈ K.grp)

def GenerationDensity (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (H : CN G) (S : Set G), S ⊆ (H.grp : Set G) →
    (∀ (C : Set G) (F : Finset (CN G)), IsCompact C → (∀ K ∈ F, K.grp < H.grp) →
      ∃ x ∈ S, x ∉ C ∧ ∀ K ∈ F, x ∉ K.grp) →
    (H.grp : Set G) ⊆ closure {y | ∃ x ∈ S, y ∈ Subgroup.normalClosure ({x} : Set G)}

end K862
