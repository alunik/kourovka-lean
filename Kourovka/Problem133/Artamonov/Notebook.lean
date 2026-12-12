import Artamonov.Construction
import Artamonov.Coproduct

set_option autoImplicit false

namespace Artamonov

/-- A negative answer to V. A. Artamonov's Kourovka Notebook Problem 13.3.
The factors are not even required to be projective. -/
theorem notebook_13_3.{u, v, w, z} :
    ∃ (P : Type) (_grp : Group P), M P ∧ Uncountable P ∧ ¬ CountablyGenerated P ∧
      Projective.{u, v} P ∧ ¬ CoproductOfCountable.{w, z} P :=
  ⟨P, inferInstance, laws, large, not_countablyGenerated large,
    projective.{u, v}, not_coproduct.{w, z} laws large T normally_generated⟩

end Artamonov

#print axioms Artamonov.notebook_13_3
