import K814.Conditional
import K814.Join
import K814.Hall
import K814.Iteration
import K814.Common

/-!
# O. H. Kegel, Kourovka Notebook 8.14(b), the LN⁺ case

There exists an existentially closed torsion-free locally nilpotent group with
a proper nontrivial characteristic subgroup.
-/

namespace K814
set_option autoImplicit false

theorem finite_amalgam : FiniteAmalgam :=
  join_actions common_action (hall iterate_law)

theorem kourovka_8_14b : Counterexample :=
  of_finite_amalgam finite_amalgam

end K814
