import IAG.ApConstruct
import IAG.Schreier

set_option autoImplicit false
noncomputable section
namespace IAG
open FreeGroup (of)
universe u

/-- Approximate an IA automorphism by one with finite support, agreeing on
a prescribed finite set and retaining the fixed letters of a small set. -/
theorem approx {X : Type u} [Infinite X] (a : Aut X) (ha : IA a) (A D : Set X)
    (hA : Small A) (hf : D.Finite) (hfix : ∀ x ∈ A, a (of x) = of x) :
    ∃ b : Aut X, IA b ∧ (∃ Y : Set X, Y.Finite ∧ Supp b Y) ∧ Ag b a D ∧
      (∀ x ∈ A, b (of x) = of x) :=
  approx_of_complete complete a ha A D hA hf hfix

end IAG
