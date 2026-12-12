import Kourovka1324.Reduction
import Kourovka1324.Long
import Kourovka1324.Cover
import Kourovka1324.BoolEnd

open Filter Topology Set Cardinal

universe u
namespace K1324

/-- Cardinal induction with no regularity requirement on the group cardinal. -/
theorem goal_induction
    (step : ∀ {G I : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [LinearOrder I] [OrderBot I] [WellFoundedLT I] {B : Subgroup G}
      (R : Ranks G I B), (B : Set G).Countable → Central G → Few G → Growth R →
      Covered (Set.univ : Set G) → AllSq G)
    (κ : Cardinal.{u}) :
    ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G],
      #G = κ → Few G → Central G → Goal G := by
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    intro G _ _ _ _ he hf hc
    have hsmall : ∀ K : Subgroup G, #K < #G → Goal K := by
      intro K hk
      exact ih (#K) (hk.trans_eq he) K rfl (few_subgroup hf K) (central_subgroup hc K)
    obtain ⟨B,hB,I,il,ib,iw,⟨R⟩⟩ := base_model hf hsmall
    let W := NF.words R
    have gr := growth R W hB hc hf
    have cv := covered R W hB hf (pseudo_of_growth R hB gr)
    exact booleanGoal hf (step R hB hc hf gr cv)

theorem infinite_of_open {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (hnd : ¬ DiscreteTopology G)
    (H : Subgroup G) (ho : IsOpen (H : Set G)) : (H : Set G).Infinite := by
  intro hfin
  apply hnd
  apply discreteTopology_of_isOpen_singleton_one
  have h := ho.sdiff (show ((H : Set G) \ {1}).Finite from hfin.sdiff).isClosed
  have he : (H : Set G) \ ((H : Set G) \ {1}) = ({1} : Set G) := by
    ext x
    simp only [Set.mem_sdiff, mem_singleton_iff]
    constructor
    · rintro ⟨hx,hx'⟩
      exact Classical.byContradiction fun hne => hx' ⟨hx,hne⟩
    · rintro rfl
      exact ⟨H.one_mem,fun h => h.2 rfl⟩
  rwa [he] at h

end K1324
