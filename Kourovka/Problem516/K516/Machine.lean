import K516.MachineSearch
import K516.MachineControl
import K516.MachineArith

/-!
Arithmetic progressions for the halting problem.

The proof uses the equivalent vector basis of primitive recursion in Mathlib.
It compiles a bounded test into counters, searches all time bounds, emits
finite control, then implements the register operations by prime powers.
-/

namespace K516

/-- The arithmetic input in Yang–Zhang, Lemma 3.1, in the form needed here. -/
theorem exists_progressions : Nonempty Progressions := by
  obtain ⟨c,hc⟩ := Counter.hard_cmd
  obtain ⟨P⟩ := Counter.lower hc
  exact Counter.arith P

end K516
