import K725.Assembly
import SmallPresentation.UndecidableSeed

namespace K725
open SmallPresentationStatements

/-- One fixed finite list of word operations already suffices. -/
theorem fixed_list : ∃ B : List (Raw 4), ¬ ComputablePred (Expressible B) := by
  obtain ⟨n, m, P, hu⟩ := UndecidableSeed.exists_undecidable_word_problem
  refine ⟨ops (relations P), ?_⟩
  intro hd
  exact hu ((computablePred_precomp hd (computable_target n)).of_eq (reduction P))

/-- Negative answer to Kourovka Notebook 7.25(c), even with bounded arities. -/
theorem kourovka_7_25_c :
    ¬ ComputablePred (fun p : Raw 3 × List (Raw 4) => Expressible p.2 p.1) := by
  obtain ⟨B, hB⟩ := fixed_list
  intro hd
  exact hB (computablePred_precomp hd (Computable.id.pair (Computable.const B)))

end K725
