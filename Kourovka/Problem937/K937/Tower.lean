import K937.Stages
import K937.Start
import K937.Cocycle
import K937.Quad

namespace K937

/-- Lift the successive finite actions, using the identity norm at repeated
levels and an Artin–Schreier extension with large odd pole at each double
cover. -/
theorem buildTower {P : Type} [Group P] [TopologicalSpace P] (c : Chain P) :
    Nonempty (Tower c) := by
  apply Stages.assemble c start
  intro n F A r hr
  rcases c.small n with hk | hk
  · exact Stages.repeatLift A (c.step n) hk r
  · obtain ⟨a, b, ha, hm, ho, hb, hc, hf⟩ :=
      highPole A (c.step n) (c.step_onto n) hk (8*r)
    exact quadLift A (c.step n) (c.step_onto n) hk r hr a b ha hm ho hb hc hf

end K937
