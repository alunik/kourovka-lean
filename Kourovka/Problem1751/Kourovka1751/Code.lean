import Kourovka1751.Peel
import Kourovka1751.CodeChange

open Filter Topology Set
noncomputable section
namespace K1751
universe u

/-- With the growth and motion hypotheses, failure of a neighborhood of
involutions would give a complementary word code and unbounded local palettes. -/
theorem coding {G I : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LinearOrder I] [OrderBot I] [WellFoundedLT I] {B : Subgroup G}
    {k : ℕ} (R : Ranks G I B) (hc : (B : Set G).Countable) (hm : Moves B)
    (hg : Growth R) (hv : Covered (Set.univ : Set G)) (hb : Bound G k) : AllSq G := by
  by_contra hn
  obtain ⟨P⟩ := Peel.Pairing.exists_of_not_allSq hn
  exact Peel.no_bound (makeCode P R hc hm hg hv) hb

end K1751
