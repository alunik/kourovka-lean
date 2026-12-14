import K516.Bridge
import K516.Machine

/-!
# Kourovka 5.16 (Cannonito and Miller)

The answer is negative. The counterexample can be chosen locally linear
over the single field of complex numbers.
-/
namespace K516

theorem linearFreenessProblem : LinearFreenessProblem := by
  obtain ⟨P⟩ := exists_progressions
  exact Double.linear_freeness P

theorem kourovka_5_16 :
    ∃ (G : Type) (_ : Group G) (_ : Countable G), LocallyLinear G ∧ ¬ EmbedsInFP G :=
  of_linear_freeness linearFreenessProblem

end K516
