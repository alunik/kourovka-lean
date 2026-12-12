import K2148.Base
import K2148.Brooks
import K2148.Iteration
import K2148.Seed

/-! A conditional reduction of Kourovka 21.48, with all remaining inputs explicit. -/
namespace K2148

/-- The geometric inputs needed on the fixed group F₂ × ℤ.
The intended A N says the base of the central extension is word hyperbolic.
Available requires arbitrarily deep fillings carrying static marked polygons,
and preservation of A whenever the central element survives. -/
def Geometry : Prop :=
  ∃ A : Subgroup Cover → Prop,
    Available A ⊥ z₀ (a₀*b₀*a₀⁻¹*b₀⁻¹) ∧ Supply A z₀

theorem kourovka_21_48_of_inputs (dual : Bavard) (geometry : Geometry) :
    Counterexample := by
  obtain ⟨A, hfirst, hsupply⟩ := geometry
  obtain ⟨q, D, hq, hcomm⟩ := brooks
  obtain ⟨Q, hQ, hz, hab⟩ := initial_charge hq hcomm
  obtain ⟨N, hN, hA, hp, he⟩ := first_filling hQ hz central hab hfirst
  have : Countable Cover := cover_countable
  let start : Stage A z₀ (D+2) :=
    ⟨N, hA, hp, D+1, by linarith [hq.nonneg], by linarith, he⟩
  exact iterate_fillings dual central hsupply start

end K2148
