import Poizat.Hierarchy
import Poizat.Residual
import Poizat.Fusion

set_option autoImplicit false
open scoped Pointwise

namespace Poizat

/-- Negative answer to B. Poizat's Kourovka 18.83, hence also to 16.88. -/
theorem kourovka_18_83 {G : Type*} [Group G] [Countable G] [Infinite G] :
    ∃ S : Set G, S.Infinite ∧ Subgroup.closure S = ⊤ ∧
      ∀ n : ℕ, ∃ g : G, g ∉ (insert 1 (S ∪ S⁻¹)) ^ n := by
  classical
  have hn : ¬Fast G := by
    intro h
    obtain ⟨F₀, p, hp⟩ := good_exists h
    obtain ⟨F, m, hF, _, hw⟩ := uniform h hp
    obtain ⟨T, hsys⟩ := hierarchy hp.2.1 hw
    exact fusion hF hsys h
  unfold Fast at hn
  push Not at hn
  obtain ⟨S, hi, hg, hs⟩ := hn
  refine ⟨S, hi, hg, fun n => ?_⟩
  by_contra! hall
  exact hs n (Set.eq_univ_of_forall hall)

end Poizat
