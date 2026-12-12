import Caprace.Assemble
import Caprace.RegularBound
import Caprace.MarkedFinish

/-! The simultaneous regularity tests and the conditional marked tests are
both taken on the same finite product of uniform permutation spaces. -/
set_option autoImplicit false
open scoped Classical
namespace Caprace

theorem regular_half {n R L : ℕ} (hd : 401 ≤ n+1) (hq : Probe.QueryFailure n R) :
    (Fintype.card (Forest n R) : ℝ) / 2 ≤ (Probe.regular n R L).card := by
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm]
  exact_mod_cast Probe.regular_card_of_query hd hq L

theorem bias_of_tests
    (hq : ∀ n R : ℕ, 401 ≤ n+1 → Probe.QueryFailure n R)
    (hm : ∀ n R L : ℕ, 401 ≤ n+1 → Spine.MarkedBound n R L (Probe.regular n R L)) :
    ∃ K : Subgroup (FreeGroup Bool), FreeGroup.of true ∈ K ∧ Commensurated K ∧ LetterBias K :=
  bias_of_random_bounds (fun n R hd => regular_half hd (hq n R hd))
    (fun n R hd => hm n R (2*R) hd)

end Caprace
#print axioms Caprace.bias_of_tests
