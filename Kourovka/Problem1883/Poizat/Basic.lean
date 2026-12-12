import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Choose

open Set Filter
open scoped Pointwise

namespace Poizat
variable {G : Type*} [Group G]

def ball (n : ℕ) (S : Set G) : Set G := (insert 1 (S ∪ S⁻¹)) ^ n

def Fast (G : Type*) [Group G] : Prop :=
  ∀ S : Set G, S.Infinite → Subgroup.closure S = ⊤ → ∃ n : ℕ, ball n S = Set.univ

def Good (F : Set G) (p : Ultrafilter G) : Prop :=
  F.Finite ∧ (∀ s : Set G, s.Finite → sᶜ ∈ p) ∧
    ∀ A ∈ p, Subgroup.closure (F ∪ A) = ⊤

end Poizat
