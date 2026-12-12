import K855.LawExt
import K855.LawSplit

/-!
# Laws of groups and their behavior under extensions

`Small A` means that some nonidentity element of the free group on the
natural numbers is a law throughout `A`. The grade first minimizes the
length of a reduced law, then maximizes the number of variables occurring.

* `Word.tagged_eval` records each generator together with the starting
  point of its positively oriented edge along a path in the top group.
* `Word.tagged_nodup` gives distinct labels for an optimal law evaluated
  on a tuple separating all failed laws. This yields `pattern_of_small`,
  `grade_right` and the nontriviality needed in `small_ext`.
* `Word.tagged_split` separates two occurrences of a repeated variable.
  Relabeling the tagged variables by numbers below the word length gives a
  reduced word with strictly smaller weight. The first finitely many
  entries of one separating tuple therefore suffice uniformly in the
  choice of the nontrivial top group. This yields `split_law` and
  `splitting`.
-/
