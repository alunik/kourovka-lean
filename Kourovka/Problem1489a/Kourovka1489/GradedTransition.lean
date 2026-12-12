import Kourovka1489.Series

/-! The kernel of a lower central transition, pulled back to the original group. -/

namespace Kourovka1489.Graded

open scoped commutatorElement

/-- Elements centralizing the term of index i modulo the term of index i+2. -/
def transitionKernel (G : Type*) [Group G] (i : ℕ) : Set G :=
  {g : G | ∀ x ∈ gamma G i, ⁅x,g⁆ ∈ gamma G (i+2)}

end Kourovka1489.Graded
