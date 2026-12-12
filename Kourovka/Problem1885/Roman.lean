import Roman.Orbit
import Roman.Finish

/-! Kourovka Notebook, 18.85 (V. A. Roman'kov).
The implication already holds under binary intersection closure. -/

namespace Roman
universe u

theorem virtually_abelian_of_intersections (G : Type u) [Group G] [Group.FG G]
    [Group.IsSolvable G] (h : IC G) : VA G := by
  apply finish h (orbitLaw h)
  intro N hN hn
  exact orbitLaw (h.quot (hn _ le_rfl))

theorem kourovka_18_85 (G : Type u) [Group G] [Group.FG G] [Group.IsSolvable G]
    (h : BooleanRat G) : VA G :=
  virtually_abelian_of_intersections G h.1

end Roman
