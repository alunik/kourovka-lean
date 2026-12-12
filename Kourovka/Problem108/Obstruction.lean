import Obstruction.Ring
import Obstruction.Witness

/-!
Kourovka Notebook, Problem 10.8 (Arnautov and Mikhalëv).
The same Hausdorff topological group works in every target universe.
-/

set_option autoImplicit false
universe u

open Topology Filter
namespace K108

theorem kourovka_10_8 :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      T2Space G ∧ IsTopologicalGroup G ∧
      ∀ (A : Type u) [NonUnitalNonAssocRing A] [TopologicalSpace A] [IsTopologicalRing A]
        (f : G → A), (∀ g h, f (g * h) = f g * f h) → ¬ Topology.IsEmbedding f := by
  refine ⟨Motion, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  intro A _ _ _ f hm he
  have close := obstruction (cen (-1)) witnesses f he.continuous hm
  have hn : (1 : Motion) ≠ cen (-1) := by
    intro h
    have hh : (0 : ℝ) = -1 := congrArg Motion.height h
    norm_num at hh
  have hu : ({cen (-1)}ᶜ : Set Motion) ∈ 𝓝 1 := compl_singleton_mem_nhds_iff.mpr hn
  rw [he.isInducing.nhds_eq_comap] at hu
  obtain ⟨s, hs, sub⟩ := Filter.mem_comap.mp hu
  exact (sub (show cen (-1) ∈ f ⁻¹' s from close s hs)) rfl

end K108

#check @K108.kourovka_10_8
#print axioms K108.kourovka_10_8
