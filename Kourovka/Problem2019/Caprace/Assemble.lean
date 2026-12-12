import Caprace.Bridge
import Caprace.Reduction

/-! Assembly of the deterministic, counting and compactness arguments
from the two quantitative estimates on random permutations. -/
set_option autoImplicit false
open scoped Classical
namespace Caprace

theorem bias_of_random_bounds
    (regular : ∀ (n R : ℕ), 401 ≤ n+1 →
      (Fintype.card (Forest n R) : ℝ) / 2 ≤ (Probe.regular n R (2*R)).card)
    (marked : ∀ (n R : ℕ), 401 ≤ n+1 →
      Spine.MarkedBound n R (2*R) (Probe.regular n R (2*R))) :
    ∃ K : Subgroup (FreeGroup Bool), FreeGroup.of true ∈ K ∧ Commensurated K ∧ LetterBias K := by
  apply bias_of_estimates
  intro n hn R
  let _ : NeZero n := ⟨by omega⟩
  refine ⟨Probe.regular n R (2*R), regular n R hn,?_⟩
  exact spine_of_mark (mark_of_bounded (marked n R hn))

end Caprace
#print axioms Caprace.bias_of_random_bounds
