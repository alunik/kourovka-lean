import K1254.Normal
import K1254.Obstruction

namespace K1254
universe v

/-- McCleary, Kourovka 12.54. The lattice of all convex lattice subgroups of
this normal-valued group has no realization by an abelian lattice-ordered group. -/
theorem kourovka_12_54 : McCleary.{v} := by
  refine ⟨Gr Idx, inferInstance, inferInstance, inferInstance, inferInstance,
    normal_of_swap gr_swap, ?_⟩
  rintro A _ _ _ ⟨Φ⟩
  obtain ⟨u⟩ := realized Φ
  exact u.impossible
end K1254
