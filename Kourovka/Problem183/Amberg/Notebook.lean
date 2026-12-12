import Amberg.Factors
import Amberg.Obstruction

/-! A counterexample to B. Amberg's question in the 18th Kourovka Notebook. -/
namespace Amberg

/-- Even without assuming normality, no subgroup of finite index is metabelian. -/
theorem kourovka_18_3 :
    ∃ (G : Type) (_ : Group G) (A B : Subgroup G),
      (∀ g : G, ∃ a ∈ A, ∃ b ∈ B, a * b = g) ∧
      (Subgroup.center A).FiniteIndex ∧
      (Subgroup.center B).FiniteIndex ∧
      ∀ H : Subgroup G, H.FiniteIndex → ¬ IsMulCommutative (_root_.commutator H) :=
  ⟨G, inferInstance, A, B, factorization, A_center, B_center, obstruction⟩

end Amberg
