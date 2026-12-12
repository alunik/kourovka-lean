import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Order.Atoms

/-!
# The internal normal form of a proper amalgam

The intersection of the two factors is the amalgamated subgroup. A syllable
is reduced when it belongs to its indicated factor and lies outside the other.
-/

namespace K196

variable {G E : Type*} [Group G]

def Reduced (A : Bool → Subgroup G) : Bool → List G → Prop
  | _, [] => True
  | c, a :: w => a ∈ A c ∧ a ∉ A (!c) ∧ Reduced A (!c) w

structure ProperAmalgam (A : Bool → Subgroup G) : Prop where
  proper : ∀ c, ∃ a ∈ A c, a ∉ A (!c)
  generate : A true ⊔ A false = ⊤
  normalForm : ∀ (c : Bool) (w : List G), w ≠ [] → Reduced A c w → w.prod ≠ 1

end K196
