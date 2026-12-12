import Kourovka1489.VariationLift
import Kourovka1489.VariationTransition
import Kourovka1489.GradedKernels

/-!
# The variation obstruction in the graded Lie algebra modulo p

The nonzero vector u gives a lift in the required group layer. A single
successor of order p ensures that all the remaining target components
are elementary, so their brackets lift without any loss.
-/

namespace Kourovka1489.Variation

open Kourovka1489.Graded
open scoped commutatorElement

variable {Q : Type*} [Group Q] {x y : Q} {i j g p : ℕ}

theorem first_ne_zero (hx : first p x ≠ 0) : x ∉ gamma Q 1 := by
  intro h
  apply hx
  apply Subtype.ext
  have hx₀ : x ∈ gamma Q 0 := Subgroup.mem_top _
  change reduce Q p (symb hx₀) = 0
  rw [(symb_eq_zero hx₀).mpr h, map_zero]

/-- In the last elementary component, a bracket onto the component
lifts to exact surjectivity of the group commutator. -/
theorem last_onto (hj : j = i+g+1) (hfin : gamma Q (j+1) = ⊥)
    (hel : Elementary Q p j) (hy : y ∈ gamma Q i)
    (honto : ∀ t ∈ W Q p (j+1), ∃ z ∈ W Q p (g+1),
      ⁅reduce Q p (symb hy), z⁆ = t) :
    ∀ t ∈ gamma Q j, ∃ z ∈ gamma Q g, ⁅y, z⁆ = t := by
  subst j
  intro t ht
  obtain ⟨v, hv, he⟩ := honto _ (reduce_mem_W p ht)
  obtain ⟨z, hz, rfl⟩ := (mem_W_iff _).mp hv
  rw [reduce_lie, lie_symb hy hz] at he
  have hbr := cmem hy hz
  have hproj : proj hbr = proj ht := embed_injective hel he
  have hsym : symb hbr = symb ht := congrArg (DirectSum.of (Gr Q) _) hproj
  have h := (symb_eq_iff hbr ht).mp hsym
  rw [hfin, Subgroup.mem_bot] at h
  exact ⟨z, hz, inv_mul_eq_one.mp h⟩

private theorem initial_bracket (hel : Elementary Q p (i+1)) (hy : y ∈ gamma Q i)
    (hk : ⁅reduce Q p (symb hy), gen Q p (first p x)⁆ = 0) :
    ⁅y, x⁆ ∈ gamma Q (i+2) := by
  have hx₀ : x ∈ gamma Q 0 := Subgroup.mem_top _
  change ⁅reduce Q p (symb hy), reduce Q p (symb hx₀)⁆ = 0 at hk
  rw [reduce_lie, lie_symb hy hx₀] at hk
  exact (reduce_symb_eq_zero_iff hel (cmem (i := i) (j := 0) hy hx₀)).mp hk

set_option maxHeartbeats 500000 in
/-- A graded vector with generic bracket evaluations contradicts the
small-centralizer bound whenever the full coset can be varied. -/
theorem impossible_mod [Finite Q] (hp : p.Prime) (hQ : IsPGroup p Q)
    (hi : 1 ≤ i) (hg : 1 ≤ g) (hj : j = i+g+1)
    (hfin : gamma Q (j+1) = ⊥) (hcard : Nat.card (gamma Q j) = p^2)
    (hcase : width Q p 0 = 3 ∨ ∃ D, 1 ≤ D ∧ D < g ∧ width Q p D = 2)
    (hx : first p x ≠ 0) (hc : Nat.card (Subgroup.centralizer {x}) ≤ p^3)
    (hthin : ∀ s, i < s → s < j → width Q p s = 1)
    (havoid : ∀ s, i < s → s+1 < j → x ∉ transitionKernel Q s)
    {u : ModLie Q p} (hu : u ∈ W Q p (i+1)) (hu₀ : u ≠ 0)
    (hk : ⁅u, gen Q p (first p x)⁆ = 0)
    (honto : ∀ t ∈ W Q p (j+1), ∃ z ∈ W Q p (g+1), ⁅u, z⁆ = t) : False := by
  obtain ⟨y, hy, rfl⟩ := (mem_W_iff _).mp hu
  have hel := elementary_of_line hp hQ (hthin (i+1) (by omega) (by omega))
  refine impossible hp hQ hi hg hj hfin hcard hcase (first_ne_zero hx) hc hy ?_
    (initial_bracket hel hy hk) ?_
    (last_onto hj hfin (hel.mono (by omega)) hy honto)
  · intro h
    exact hu₀ (by rw [(symb_eq_zero hy).mpr h, map_zero])
  · intro s hs hsj
    exact step_of_notMem hp hQ (hthin (s+1) (by omega) hsj) (havoid s hs hsj)

end Kourovka1489.Variation
