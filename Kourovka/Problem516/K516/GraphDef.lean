import K516.Basic

/-! A graph group has one generator per vertex and commutator relators along the edges. -/
namespace K516

open scoped commutatorElement

def commRels {ι : Type} (R : ι → ι → Prop) : Set (FreeGroup ι) :=
  {w | ∃ i j, R i j ∧ w = ⁅FreeGroup.of i, FreeGroup.of j⁆}

end K516

