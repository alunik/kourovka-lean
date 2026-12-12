import Kourovka1349.Construction
import Kourovka1349.Reduction

open Topology
universe u

namespace Kourovka1349

/-- A positive solution of V. I. Malykhin's question, Kourovka 13.49.
The cofinite condition expresses freeness. -/
theorem kourovka_13_49 {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G]
    (h : {p : Ultrafilter G | (p : Filter G) ≤ Filter.cofinite ∧
      (p : Filter G) ≤ 𝓝 (1 : G)}.Infinite) :
    ∃ S : Set G, Dense S ∧ Dense Sᶜ :=
  reduce_to_chain (fun {_} _ _ _ _ => resolve_chain) h

end Kourovka1349
