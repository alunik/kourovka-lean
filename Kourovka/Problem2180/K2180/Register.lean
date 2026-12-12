import K2180.Cover

namespace K2180
open Recursion Set
/-- A countable list of maps to be kept during the next enlargement. -/
structure Register where
  charts : Set Chart
  lines : Set Line
  small : charts.Countable
  few : lines.Countable

def Register.Lifted (G : Register) (L : Cover) :=
  (∀ c ∈ G.charts, ∃ d : Chart, L.maps c d) ∧ (∀ f ∈ G.lines, ∃ g : Line, L.maps f g)

end K2180
