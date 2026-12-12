import K2148.Marking

/-! Stability under the ordered corrections on one free side of a polygon. -/
namespace K2148.Marking

variable {G C : Type} [Group G] [MulAction G C] [DecidableEq C] {B : ℝ}

/-- The corrected label still belongs to the permitted set, independently
of the starting vertex and of the chosen integer corrections. -/
def Permitted (M : Marking G C B) (f : C → G) (X : Set G) : Prop :=
  ∀ x ∈ X, ∀ a : G, ∀ l : List (C × ℤ), l.map Prod.fst = (M.marks a (a*x)).map Prod.fst →
    Correction.step f a l x ∈ X

end K2148.Marking
