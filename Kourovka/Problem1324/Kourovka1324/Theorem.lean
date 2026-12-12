import Kourovka1324.Assembly
import Kourovka1324.Change
import Kourovka1324.Peel

/-!
# Kourovka Notebook 13.24, E. G. Zelenyuk

The question is understood for Hausdorff topological groups, as specified in
the proposer's 1997 paper. The finiteness hypothesis counts the principal
ultrafilter at the identity as well. The statement includes infinitude to
make the exact exponent of the subgroup explicit.
-/

set_option autoImplicit false
open Filter Topology Set Cardinal

universe u
namespace K1324

theorem kourovka_13_24 {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (hnd : ¬ DiscreteTopology G)
    (hf : {p : Ultrafilter G | (p : Filter G) ≤ 𝓝 (1 : G)}.Finite) :
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧ (H : Set G).Countable ∧
      (H : Set G).Infinite ∧ ∀ x ∈ H, x * x = 1 := by
  have hg : Goal G := by
    apply reduction hf
    intro K hk hc
    apply goal_induction (κ := #K) _ K rfl hk hc
    intro A I _ _ _ _ _ _ _ B R hB hcentral hfew gr cov
    exact allSq_of_code hfew (makeCode R hB hcentral gr cov)
  obtain ⟨H,ho,hc,hs⟩ := hg
  exact ⟨H,ho,hc,infinite_of_open hnd H ho,hs⟩

end K1324
