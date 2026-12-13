import K228.Score
import K228.Reverse
import K228.Rotate
import K228.Nonneg
import K228.OneRound
import K228.Final

/-! # Kourovka 2.28 — A. I. Kokorin

An order-preserving embedding of any bi-ordered group into a group in
which every two-sided partial order extends to a two-sided linear order.
The two total orders on the host need not be the same.
-/

namespace K228
universe u

theorem answer (G : Type u) [Group G] [LinearOrder G]
    [MulLeftMono G] [MulRightMono G] : Answer G := by
  apply final_of_round
  intro J _ _ _ _
  apply oneRound
  intro C
  have r := Word.score_rule C
  exact ⟨Word.score, r, r.rotate, r.reversal, r.cancel, r.nonneg⟩

end K228
