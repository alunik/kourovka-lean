import K814.Build
import K814.Ready
import K814.Noetherian
import K814.Large
import K814.Steps
import K814.Hom
import K814.Central
import K814.GapSeed
import K814.Isolate
import K814.Apply
import K814.Dense

namespace K814

theorem count_closed : CountClosed := by
  obtain ⟨H,s,r⟩ := build_ready (fun n => chart_count nil_fg n)
  exact ⟨H, inferInstance, s.ct, ready_closed s r⟩

/-- The reduction to the three auxiliary results in section 9 of Leinen. -/
theorem of_classical (ex : SeriesExistence) (am : Amalgamation) (co : Controllers) :
    Counterexample := by
  have series (G : Type) [Group G] [Countable G] (h : Closed G) :
      ISeries (R (G := G)) :=
    intrinsic_series ex h.1 (forces_unique am co h)
  refine assemble (fun G _ _ h => (series G h).laws) ?_ ?_
  · intro G _ _ h
    have s := series G h
    have e : Extends G := extends_of_classical am co h s
    have b : Basic G := by
      refine basic_of_levels s.laws (hom_of_extension h.1 s e) (dense_of_ext h.1 s e) ?_
      intro A ha
      let : Group.FG A := ha
      exact finite_levels (h.1.of_injective A.subtype A.subtype_injective) _
        (s.pull A.subtype A.subtype_injective)
    have c := central_of_extension h.1 s e
    exact omit_of_steps b (move_of_central b h.1 c) (insert_of_central b h.1 c)
  · obtain ⟨G,g,ct,h⟩ := count_closed
    have s := series G h
    exact ⟨G,g,ct,h,seed_of_ext h.1 s (extends_of_classical am co h s)⟩

end K814
