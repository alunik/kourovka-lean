import K1829.TowerProduct
import K1829.TowerInduce
import K1829.ProjectAction

set_option autoImplicit false

namespace K1829
open SemidirectProduct Tower Projection

/-- Transfer a cyclic subgroup action through an abnormal factorization and a
function group with equivariance under left translation by the chosen subgroup. -/
theorem transfer {F : GClass} (h : Rules F) {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hne : p ≠ q) (hpr : p ≠ r) (hall : AllP F q)
    {V R : Type} [Group V] [Group R] [Finite V] [Finite R]
    (hv : IsPGroup p V) (hc : ∀ v w : V, Commute v w) (hR : Nat.card R = r)
    (φ : R →* MulAut V) (hfree : FixedFree φ) (hX : F (V ⋊[φ] R))
    (hw : ∀ (W : Type) [Group W] [Finite W], IsPGroup q W → ∀ a : R →* MulAut W, F (W ⋊[a] R))
    {Q U : Type} [Group Q] [Group U] [Finite Q] [Finite U]
    (hqQ : IsPGroup q Q) (hpU : IsPGroup p U) (hcy : IsCyclic U)
    (i : U →* V) (hi : Function.Injective i) (a : U →* MulAut Q) : F (Q ⋊[a] U) := by
  let : Finite (V ⋊[φ] R) := finiteSD φ
  let j : U →* V ⋊[φ] R := inl.comp i
  have hj : Function.Injective j := inl_injective.comp hi
  have hW := space_isPGroup j a hq hqQ
  have hWV := baseInClass φ (induced j a) h hp hq hr hne hpr hall hv hR hfree hX hW hw
  have hWU := smallInClass φ (induced j a) h hc i hi hWV
  exact h.projectAction hp hq hne hall hqQ hpU hcy a ((induced j a).comp j)
    (evaluation j a) (includeAtOne j a hj) (eval_include j a hj)
    (eval_induced j a) (include_induced j a hj) (commute_include j a hj) hWU

end K1829
