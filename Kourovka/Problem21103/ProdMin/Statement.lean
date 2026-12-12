import ProdMin.Tower
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-!
The two-sided Cauchy condition is written as the conjunction of the left
and right Cauchy conditions. Both differences must tend to the identity
along the product of the same proper filter with itself.
-/
namespace ProdMin
open Filter Topology

def RaikovComplete (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ F : Filter G, F.NeBot →
    Tendsto (fun p : G × G => p.1⁻¹ * p.2) (F ×ˢ F) (𝓝 1) →
    Tendsto (fun p : G × G => p.2 * p.1⁻¹) (F ×ˢ F) (𝓝 1) →
    ∃ a : G, F ≤ 𝓝 a

theorem raikov_of_locallyCompact (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] : RaikovComplete G := by
  let : UniformSpace G := IsTopologicalGroup.leftUniformSpace G
  have : IsLeftUniformGroup G := { uniformity_eq := rfl }
  have : CompleteSpace G := IsLeftUniformGroup.completeSpace_of_weaklyLocallyCompactSpace G
  intro F hF hL _
  have hC : Cauchy F := ⟨hF, tendsto_iff_comap.mp hL⟩
  exact cauchy_iff_exists_le_nhds.mp hC

/-- A countable counterexample, including local compactness as an additional conclusion. -/
def Counterexample : Prop :=
  ∃ G : ℕ → Type, ∃ (_ : ∀ n, Group (G n)), ∃ (_ : ∀ n, TopologicalSpace (G n)),
    (∀ n, T2Space (G n) ∧ IsTopologicalGroup (G n) ∧ LocallyCompactSpace (G n) ∧
      RaikovComplete (G n) ∧ Minimal (G n)) ∧ ¬ Minimal (∀ n, G n)

end ProdMin
