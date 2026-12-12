import K1798.Assembly
import K1798.Abelian

namespace K1798
universe u
set_option autoImplicit false

/-- Peter M. Neumann's Kourovka Notebook question 17.98(a), affirmatively. -/
theorem kourovka_17_98a (G : Type u) [Group G] [Group.FG G] (hs : SmallVar G) :
    MaxN G :=
  small_maxN hs (@fg_of_countable_square.{u})

end K1798
