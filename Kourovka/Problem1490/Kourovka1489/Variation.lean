import Kourovka1489.PowerGroup

/-!
# Varying an element with small centralizer

All indices measure depth from zero. In particular the derived subgroup
is `gamma Q 1`, and a bracket of depths i and g has depth at least i+g+1.
-/

namespace Kourovka1489.Variation

open scoped commutatorElement

universe u

variable {Q : Type u} [Group Q] {x y z : Q} {i j g D p : ℕ}

private theorem comm_eq_mem_centralizer {a b : Q}
    (h : ⁅x⁻¹, a⁆ = ⁅x⁻¹, b⁆) : a⁻¹ * b ∈ Subgroup.centralizer {x} := by
  have he := congrArg (fun c => a⁻¹ * x * c * b) h
  simp only [commutatorElement_def, inv_inv] at he
  group at he
  rw [Subgroup.mem_centralizer_singleton_iff]
  simpa only [mul_assoc, zpow_neg_one] using he.symm

variable [Finite Q]

/-- Conjugation by the term of depth D fills the coset modulo the next
term when its stabilizer has the order of the D-th factor. -/
theorem conjugate_by_gamma (hp : p.Prime) (hQ : IsPGroup p Q)
    (hc : Nat.card (Subgroup.centralizer {x} ⊓ gamma Q D : Subgroup Q) = p^width Q p D)
    (hz : z ∈ gamma Q (D+1)) : ∃ a ∈ gamma Q D, a*x*a⁻¹ = x*z := by
  let H := gamma Q D
  let K := gamma Q (D+1)
  let C := Subgroup.centralizer ({x} : Set Q)
  let S := C.subgroupOf H
  have hidx := Subgroup.relIndex_mul_card (Subgroup.centralizer {x}) (gamma Q D)
  rw [hc, factor_card Q hp hQ D, mul_comm (p^width Q p D)] at hidx
  have hcard : Nat.card (H ⧸ S) = Nat.card K :=
    Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hidx
  obtain ⟨r, hr⟩ := Function.surjective_iff_hasRightInverse.mp
    (QuotientGroup.mk_surjective (s := S))
  have hm (q : H ⧸ S) : ⁅x⁻¹, (r q).val⁆ ∈ K := by
    rw [← commutatorElement_inv]
    exact K.inv_mem (Subgroup.commutator_mem_commutator (r q).property (Subgroup.mem_top _))
  let d : (H ⧸ S) → K := fun q => ⟨_, hm q⟩
  have hinj : Function.Injective d := by
    intro a b h
    have he : ⁅x⁻¹, (r a).val⁆ = ⁅x⁻¹, (r b).val⁆ := congrArg Subtype.val h
    have hab : ((r a : H) : H ⧸ S) = r b :=
      QuotientGroup.eq.mpr (comm_eq_mem_centralizer he)
    exact (hr a).symm.trans (hab.trans (hr b))
  obtain ⟨a, ha⟩ := ((Nat.bijective_iff_injective_and_card d).mpr
    ⟨hinj, hcard⟩).surjective ⟨z, hz⟩
  have he : ⁅x⁻¹, (r a).val⁆ = z := congrArg Subtype.val ha
  refine ⟨(r a).val, (r a).property, ?_⟩
  rw [← he, commutatorElement_def]
  group

/-- A conjugate element has the same centralizer order. -/
theorem centralizer_card_congr (h : IsConj x y) :
    Nat.card (Subgroup.centralizer {x}) = Nat.card (Subgroup.centralizer {y}) := by
  have he : (Subgroup.centralizer {x}).index = (Subgroup.centralizer {y}).index := by
    rw [Subgroup.index_centralizer_eq_ncard, Subgroup.index_centralizer_eq_ncard,
      h.conjugatesOf_eq]
  apply Nat.eq_of_mul_eq_mul_left (Subgroup.index_pos (H := Subgroup.centralizer {x}))
  rw [Subgroup.index_mul_card, he, Subgroup.index_mul_card]

/-- The last nonzero term forces equality in the small-centralizer bound. -/
theorem centralizer_eq (hp : p.Prime) (hQ : IsPGroup p Q)
    (hj : 1 ≤ j) (hfin : gamma Q (j+1) = ⊥) (hcard : Nat.card (gamma Q j) = p^2)
    (hx : x ∉ gamma Q 1) (hc : Nat.card (Subgroup.centralizer {x}) ≤ p^3) :
    Nat.card (Subgroup.centralizer {x}) = p^3 := by
  have hcent : gamma Q j ≤ Subgroup.center Q :=
    Subgroup.commutator_top_right_eq_bot_iff_le_center.mp hfin
  have hlt : gamma Q j < Subgroup.centralizer {x} := by
    refine ⟨hcent.trans (Subgroup.center_le_centralizer _), ?_⟩
    intro h
    exact hx (Subgroup.lowerCentralSeries_antitone _ hj
      (h (Subgroup.mem_centralizer_singleton_iff.mpr rfl)))
  have h := Power.subgroup_step hp hQ hlt
  rw [hcard, ← pow_succ] at h
  exact le_antisymm hc h

/-- Intersecting the centralizer with any earlier term inside the derived
subgroup gives precisely the last term. -/
theorem centralizer_inf_gamma (hp : p.Prime) (hQ : IsPGroup p Q)
    (hd : 1 ≤ D) (hdj : D ≤ j) (hfin : gamma Q (j+1) = ⊥)
    (hcard : Nat.card (gamma Q j) = p^2)
    (hx : x ∉ gamma Q 1) (hc : Nat.card (Subgroup.centralizer {x}) ≤ p^3) :
    Subgroup.centralizer {x} ⊓ gamma Q D = gamma Q j := by
  have hcent : gamma Q j ≤ Subgroup.center Q :=
    Subgroup.commutator_top_right_eq_bot_iff_le_center.mp hfin
  have hlt : Subgroup.centralizer {x} ⊓ gamma Q D < Subgroup.centralizer {x} := by
    refine ⟨inf_le_left, ?_⟩
    intro h
    exact hx (Subgroup.lowerCentralSeries_antitone _ hd
      (h (Subgroup.mem_centralizer_singleton_iff.mpr rfl)).2)
  symm
  apply Subgroup.eq_of_le_of_card_ge (le_inf (hcent.trans (Subgroup.center_le_centralizer _))
    (Subgroup.lowerCentralSeries_antitone _ hdj))
  apply Nat.le_of_mul_le_mul_right _ hp.pos
  rw [hcard, ← pow_succ]
  exact (Power.subgroup_step hp hQ hlt).trans hc


/-- Either the full group or an earlier double supplies enough conjugating
elements to fill the required coset. -/
theorem variation (hp : p.Prime) (hQ : IsPGroup p Q)
    (hg : 1 ≤ g) (hgj : g ≤ j) (hfin : gamma Q (j+1) = ⊥)
    (hcard : Nat.card (gamma Q j) = p^2)
    (hcase : width Q p 0 = 3 ∨ ∃ D, 1 ≤ D ∧ D < g ∧ width Q p D = 2)
    (hx : x ∉ gamma Q 1) (hc : Nat.card (Subgroup.centralizer {x}) ≤ p^3)
    (hz : z ∈ gamma Q g) :
    IsConj x (x*z) ∧ Nat.card (Subgroup.centralizer {x*z}) = p^3 ∧
      Subgroup.centralizer {x*z} ⊓ gamma Q 1 = gamma Q j := by
  have hxc := centralizer_eq hp hQ (hg.trans hgj) hfin hcard hx hc
  have hconj : IsConj x (x*z) := by
    obtain ⟨d, hd, hdcard⟩ :
        ∃ d, d < g ∧ Nat.card (Subgroup.centralizer {x} ⊓ gamma Q d : Subgroup Q) =
          p^width Q p d := by
      rcases hcase with h | ⟨D, hD, hDg, h⟩
      · refine ⟨0, hg, ?_⟩
        rw [gamma, Subgroup.lowerCentralSeries_zero, inf_top_eq, h, hxc]
      · exact ⟨D, hDg, by
          rw [centralizer_inf_gamma hp hQ hD (hDg.le.trans hgj) hfin hcard hx hc,
            hcard, h]⟩
    obtain ⟨a, -, ha⟩ := conjugate_by_gamma hp hQ hdcard
      (Subgroup.lowerCentralSeries_antitone _ (show d+1 ≤ g from hd) hz)
    exact isConj_iff.mpr ⟨a, ha⟩
  have hcc := (centralizer_card_congr hconj).symm.trans hxc
  have hn : x*z ∉ gamma Q 1 := by
    intro h
    have he := (gamma Q 1).mul_mem h ((gamma Q 1).inv_mem
      (Subgroup.lowerCentralSeries_antitone _ hg hz))
    rw [mul_inv_cancel_right] at he
    exact hx he
  exact ⟨hconj, hcc, centralizer_inf_gamma hp hQ le_rfl (hg.trans hgj)
    hfin hcard hn hcc.le⟩

end Kourovka1489.Variation
