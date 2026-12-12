import K2179.Cuts
import K2179.Shortening

/-! # Kourovka Notebook 21.79 (Lodha and Navas)

The construction starts with oriented unit intervals. For any moving
word the refinement in Shortening chooses a bounded script before the
exponent. The limiting argument in Limit gives a single nontrivial
finitely generated left-ordered group with every element distorted.
-/

namespace K2179

/-- Every element has zero stable word length for one finite generating
family of a nontrivial left-orderable group. -/
theorem answer : Question :=
  Stages.answer_of_moving Stages.moving_step

end K2179

#check @K2179.answer
#print axioms K2179.answer
