import K862.Necessity
import K862.Density
import K862.Sufficiency

/-!
# Kourovka Notebook 8.62 (I. V. Protasov)
Both intrinsic descriptions hold in particular for every locally pronilpotent group
in the question. Neither implication needs a nilpotence hypothesis.
-/
set_option autoImplicit false
universe u
namespace K862

theorem kourovka_8_62 (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] :
    (IsCompact (Set.univ : Set (CN G)) ↔ MinimumCondition G ∧ FiniteAvoidance G) ∧
    (IsCompact (Set.univ : Set (CN G)) ↔ MinimumCondition G ∧ GenerationDensity G) := by
  constructor
  · exact ⟨necessary, fun h => sufficient h.1 (density_of_avoidance h.2)⟩
  · exact ⟨fun hc => ⟨(necessary hc).1, density_of_avoidance (necessary hc).2⟩,
      fun h => sufficient h.1 h.2⟩

end K862
