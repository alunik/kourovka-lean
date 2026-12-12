import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Finiteness

set_option autoImplicit false

namespace K55

/-- A counterexample to Wehrfritz's Kourovka problem 5.5.
The abelian subgroup is the kernel of `f`. Successive kernels of `p`, `q`, `r`
give a subnormal series for the quotient with cyclic factors. -/
def Question : Prop :=
  ∃ (G : Type) (_ : Group G), Group.FG G ∧
    (∃ (Q : Type) (_ : Group Q) (f : G →* Q),
      Function.Surjective f ∧ IsMulCommutative f.ker ∧
      ∃ (p : Q →* Multiplicative ℤ) (q : p.ker →* Multiplicative ℤ)
        (r : q.ker →* Multiplicative ℤ), IsCyclic r.ker) ∧
    ∀ (M : Type) [Group M] [Group.FG M] [IsMulCommutative (commutator M)]
      (φ : G →* MulAut M), ¬ Function.Injective φ

end K55
