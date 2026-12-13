import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Order.Interval.Set.OrdConnected
namespace K228
universe u
variable {G : Type u} [Group G]
inductive N (x : G) : G → Prop
  | conj (g : G) : N x (g * x * g⁻¹)
  | mul {a b : G} : N x a → N x b → N x (a * b)
def Meets (x y : G) : Prop := ∃ z, N x z ∧ N y z
def Conv [LinearOrder G] (D : Subgroup G) : Prop := Set.OrdConnected (D : Set G)
end K228
