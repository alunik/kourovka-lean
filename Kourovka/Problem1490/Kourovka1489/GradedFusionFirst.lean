import Kourovka1489.Profile
import Kourovka1489.GradedMod

/-!
# The first factor in the nonabelian case

A cyclic first quotient would make the second quotient commutative, since
its kernel over the first quotient is central.
-/

namespace Kourovka1489

universe u

variable (G : Type u) [Group G]

theorem not_cyclic_first [Group.IsNilpotent G] (hc : 2 ≤ Group.nilpotencyClass G) :
    ¬ IsCyclic («prefix» G 1) := by
  intro h
  let : IsCyclic («prefix» G 2 ⧸ layer G 1) := (prefixQuotEquiv G 1).isCyclic.mpr h
  have hcent : (QuotientGroup.mk' (layer G 1)).ker ≤ Subgroup.center («prefix» G 2) := by
    rw [QuotientGroup.ker_mk']
    exact layer_central G 1
  have hcomm : IsMulCommutative («prefix» G 2) :=
    (QuotientGroup.mk' (layer G 1)).isMulCommutative_of_isCyclic_of_ker_le_center hcent
  have hle : gamma G 1 ≤ gamma G 2 :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hcomm
  exact (gamma_lt G (i := 1) hc).not_ge hle

variable [Finite G] {p : ℕ}

private theorem card_first (hp : p.Prime) (hG : IsPGroup p G) :
    Nat.card («prefix» G 1) = p^width G p 0 := by
  have h0 : level G p 0 = 0 := Nat.sub_self _
  have h1 : level G p 1 = level G p 0 + width G p 0 := level_succ G p 0
  rw [prefix_card G hp hG 1, h1, h0, zero_add]

theorem two_le_first_width (hp : p.Prime) (hG : IsPGroup p G)
    (hc : 2 ≤ Group.nilpotencyClass G) : 2 ≤ width G p 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := hG.isNilpotent
  by_contra! h
  apply not_cyclic_first G hc
  apply isCyclic_of_card_dvd_prime (p := p)
  rw [card_first G hp hG]
  simpa only [pow_one] using pow_dvd_pow p (show width G p 0 ≤ 1 by omega)

/-- At width two the noncyclic abelianization has exponent p. -/
theorem elementary_first_of_width_two (hp : p.Prime) (hG : IsPGroup p G)
    (hc : 2 ≤ Group.nilpotencyClass G) (hw : width G p 0 = 2) :
    Graded.Elementary G p 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := hG.isNilpotent
  have hcard : Nat.card («prefix» G 1) = p^2 := by rw [card_first G hp hG, hw]
  have hexp (x : «prefix» G 1) : x^p = 1 := by
    have h := orderOf_dvd_natCard x
    rw [hcard] at h
    obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow hp).mp h
    by_cases h₂ : k = 2
    · exact (not_cyclic_first G hc
        (isCyclic_of_orderOf_eq_card x (by rw [he, h₂, hcard]))).elim
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [he]
    simpa only [pow_one] using pow_dvd_pow p (show k ≤ 1 by omega)
  intro a
  change a.toMul ^ p = 1
  exact Subtype.ext (hexp a.toMul.val)

theorem finrank_first_of_width_two [Fact p.Prime] (hG : IsPGroup p G)
    (hc : 2 ≤ Group.nilpotencyClass G) (hw : width G p 0 = 2) :
    Module.finrank (ZMod p) (Graded.W G p 1) = 2 :=
  (Graded.finrank_eq_width hG (elementary_first_of_width_two G Fact.out hG hc hw)).trans hw

end Kourovka1489
