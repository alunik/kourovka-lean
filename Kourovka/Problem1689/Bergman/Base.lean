import Tolstykh.Core

set_option autoImplicit false

namespace Bergman
universe u

/-- Each row is indexed by a free group of shifts. The right summand is left in reserve. -/
abbrev Board (X : Type u) := (X × FreeGroup ℕ) ⊕ X

end Bergman
