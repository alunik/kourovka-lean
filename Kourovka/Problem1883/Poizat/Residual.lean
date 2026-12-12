import Poizat.Basic
import Poizat.ResidualGenerators
import Poizat.ResidualCover

open Set Filter

namespace Poizat

/-- If every infinite generating set has bounded width, there is a
fixed finite set which, together with any member of one free ultrafilter,
generates the group. -/
theorem good_exists {G : Type*} [Group G] [Countable G] [Infinite G] (h : Fast G) :
    ∃ (F : Set G) (p : Ultrafilter G), Good F p := by
  obtain ⟨F, hF, htest⟩ := Residual.finite_test_set h
  exact ⟨F, Residual.good_of_test_set hF htest⟩

end Poizat
