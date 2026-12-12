import Caprace.FinalBounds
import Caprace.MarkedEstimate
import Caprace.ProbeFinal
import Caprace.ProbeFailure

/-!
# Kourovka Notebook 20.19 (P.-E. Caprace)

The witnesses lie in the free group on two generators. The first contains
the second generator. Its nonidentity elements have strictly more instances
of that generator than of the other one in their reduced words, counting
both orientations. Exchanging the generators gives the other subgroup.
-/
set_option autoImplicit false
open scoped Classical
namespace Caprace

theorem uniform_tests (n R : ℕ) (hd : 401 ≤ n+1) : Probe.QueryFailure n R := by
  apply Probe.failure_of_windows hd
  intro I inst k N σ Q u hr hne hl m t h r
  exact Q.window h u r hd hr hne hl

theorem exists_letter_bias :
    ∃ K : Subgroup (FreeGroup Bool), FreeGroup.of true ∈ K ∧ Commensurated K ∧ LetterBias K :=
  bias_of_tests uniform_tests Spine.marked_estimate

/-- An affirmative answer in the nonabelian free group of rank two. -/
theorem kourovka_20_19 :
    ∃ A B : Subgroup (FreeGroup Bool), Infinite A ∧ Infinite B ∧
      Commensurated A ∧ Commensurated B ∧ A ⊓ B = ⊥ := by
  obtain ⟨K,hb,hc,h⟩ := exists_letter_bias
  exact pair_of_bias K hc (infinitely_many_b K hb) h

end Caprace

#print Caprace.Commensurated
#check Caprace.kourovka_20_19
#print axioms Caprace.exists_letter_bias
#print axioms Caprace.kourovka_20_19
