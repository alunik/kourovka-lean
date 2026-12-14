import K814.Result
import K814.CountAmalgam
import K814.Force
import K814.Control
import K814.Heisenberg

namespace K814
theorem reduction (ex : SeriesExistence) (fa : FiniteAmalgam) : Counterexample :=
  of_classical ex (count_amalgam fa) (controllers (force_pair fa heis))
#print axioms K814.reduction
end K814
