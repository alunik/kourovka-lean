import Kourovka1489.GradedMod

/-! The Lie-algebra hypothesis on a group element used in the variation argument. -/

namespace Kourovka1489.Graded

/-- A nonzero initial-layer element annihilated by x and covering the last layer
by commutation with the degree g+1 component. All indices are zero-based. -/
def Good (G : Type*) [Group G] (p i g j : ℕ) (x : G) : Prop :=
  ∃ u ∈ W G p (i+1), u ≠ 0 ∧ ⁅u,gen G p (first p x)⁆ = 0 ∧
    ∀ t ∈ W G p (j+1), ∃ z ∈ W G p (g+1), ⁅u,z⁆ = t

end Kourovka1489.Graded
