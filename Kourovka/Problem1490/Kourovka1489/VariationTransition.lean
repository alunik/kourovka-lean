import Kourovka1489.GradedTransition
import Kourovka1489.Factors

/-!
# Bracketing onto a singleton layer

A single nonvanishing bracket generates the whole successor layer,
and powers of its input give its powers modulo the next term.
-/

namespace Kourovka1489.Variation

open scoped commutatorElement

variable {Q : Type*} [Group Q] [Finite Q] {x : Q} {s p : ℕ}

/-- Outside the transition kernel, the bracket onto a successor of
order p is surjective. -/
theorem step_of_notMem (hp : p.Prime) (hQ : IsPGroup p Q)
    (hw : width Q p (s+1) = 1) (hx : x ∉ Graded.transitionKernel Q s) :
    ∀ t ∈ gamma Q (s+1), ∃ v ∈ gamma Q s, ⁅v, x⁆ / t ∈ gamma Q (s+2) := by
  let : Fact p.Prime := ⟨hp⟩
  change ¬ ∀ v ∈ gamma Q s, ⁅v, x⁆ ∈ gamma Q (s+2) at hx
  push Not at hx
  obtain ⟨v, hv, hn⟩ := hx
  intro t ht
  let f := QuotientGroup.mk' (gamma Q (s+2))
  have hbr : ⁅v, x⁆ ∈ gamma Q (s+1) :=
    Subgroup.commutator_mem_commutator hv (Subgroup.mem_top x)
  let a : layer Q (s+1) := ⟨f ⁅v, x⁆, ⁅v, x⁆, hbr, rfl⟩
  let b : layer Q (s+1) := ⟨f t, t, ht, rfl⟩
  have ha : a ≠ 1 := by
    intro he
    exact hn ((QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val he))
  have hcard : Nat.card (layer Q (s+1)) = p := by
    rw [layer_card Q hp hQ (s+1), hw, pow_one]
  obtain ⟨n, he⟩ := (Submonoid.mem_powers_iff b a).mp
    (mem_powers_of_prime_card hcard (g' := b) ha)
  have hh : (f ⁅v, x⁆)^n = f t := congrArg Subtype.val he
  have hc : Commute (f v) ⁅f v, f x⁆ := by
    rw [← map_commutatorElement]
    exact Subgroup.mem_center_iff.mp (layer_central Q (s+1) a.property) (f v)
  refine ⟨v^n, (gamma Q s).pow_mem hv n, QuotientGroup.eq_iff_div_mem.mp ?_⟩
  change f ⁅v^n, x⁆ = f t
  rw [map_commutatorElement, map_pow, ← hc.commutatorElement_pow_left,
    ← map_commutatorElement, hh]

end Kourovka1489.Variation
