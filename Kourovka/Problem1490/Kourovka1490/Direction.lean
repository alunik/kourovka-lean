import Kourovka1490.PowerDensity
import Kourovka1489.PairChoice
import Kourovka1489.PowerGroup

/-!
# Normalized directions at a final double

The forbidden directions are specified by a finite set of slopes.
-/

namespace Kourovka1490.Direction

open Kourovka1489 Finset

variable {Q : Type*} [Group Q] [Finite Q] {p K : ℕ}

theorem power_mem (hp : p.Prime) (hQ : IsPGroup p Q)
    (N : Subgroup Q) [N.Normal] (hcent : N ≤ Subgroup.center Q)
    (hsize : p^2 ≤ Nat.card N) {g : Q}
    (hc : Nat.card (Subgroup.centralizer {g}) ≤ p^3) : g^p ∈ N := by
  have hle : N ≤ Subgroup.centralizer ({g} : Set Q) := fun y hy =>
    Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_center_iff.mp (hcent hy) g).symm
  have h := Kourovka1489.Power.pow_mem_of_centralizer hp hQ N g 1 hle
    (hc.trans (by rw [pow_succ p 2, pow_one]; exact Nat.mul_le_mul_right _ hsize))
  rwa [pow_one] at h

/-- The lifts used for the conjugation argument generate the group. -/
theorem generates (hp : p.Prime) (hQ : IsPGroup p Q)
    (hk : Nat.card (ConjClasses Q) ≤ K*p^3) (hK : K+1 < p)
    (N : Subgroup Q) [N.Normal] (hcent : N ≤ Subgroup.center Q)
    (hsize : p^2 ≤ Nat.card N) :
    Subgroup.closure {g : Q | g^p ∈ N} = ⊤ := by
  by_contra hn
  obtain ⟨g,hg⟩ := ((Pair.centralizers hp hQ hk).union (Pair.subgroup hp hQ _ hn)).avoid hK
  have hc : Nat.card (Subgroup.centralizer {g}) ≤ p^3 :=
    le_of_not_gt (fun h => hg (Or.inl h))
  exact hg (Or.inr (Subgroup.subset_closure (power_mem hp hQ N hcent hsize hc)))

variable [Fact p.Prime]

def Admissible (π : Kourovka1490.Power.Plane Q p) (N : Subgroup Q)
    (bad : Finset (ZMod p)) (t : ZMod p) : Prop :=
  t ∉ bad ∧ ∃ g : Q, g^p ∈ N ∧ π.u g = 1 ∧ π.v g = t

private theorem small_kernel (u : Q → ZMod p) (hu : ∀ g h, u (g*h) = u g + u h)
    (hs : ∀ x, ∃ g, u g = x) : Pair.Small p 1 {g | u g = 0} := by
  classical
  let := Fintype.ofFinite Q
  unfold Pair.Small
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_subtype,
    one_mul, Nat.card_eq_fintype_card, mul_comm _ p]
  exact Kourovka1490.Power.fiber_bound u hu hs

private theorem vertical (π : Kourovka1490.Power.Plane Q p) :
    Pair.Small p 1 {g | π.u g = 0} := by
  apply small_kernel π.u π.umul
  intro x
  obtain ⟨g,hg,_⟩ := π.onto x 0
  exact ⟨g,hg⟩

private theorem line (π : Kourovka1490.Power.Plane Q p) (t : ZMod p) :
    Pair.Small p 1 {g | π.v g = t * π.u g} := by
  have e : {g | π.v g = t * π.u g} = {g | π.v g - t * π.u g = 0} := by
    ext g
    exact sub_eq_zero.symm
  rw [e]
  apply small_kernel (fun g => π.v g - t * π.u g)
  · intro g h
    rw [π.vmul, π.umul, mul_add]
    abel
  · intro x
    obtain ⟨g,hu,hv⟩ := π.onto 0 x
    exact ⟨g, by simp [hu,hv]⟩

private theorem lines (π : Kourovka1490.Power.Plane Q p) (B : Finset (ZMod p)) :
    Pair.Small p B.card {g | ∃ t ∈ B, π.v g = t * π.u g} := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [Pair.Small]
  | @insert t B ht ih =>
    have he : {g | ∃ s ∈ insert t B, π.v g = s * π.u g} =
        {g | π.v g = t * π.u g} ∪ {g | ∃ s ∈ B, π.v g = s * π.u g} := by
      ext g
      simp
    rw [he,card_insert_of_notMem ht,Nat.add_comm]
    exact (line π t).union ih

/-- Vertical and forbidden directions each consume at most one more
multiple of the group order divided by p. -/
theorem avoid (hQ : IsPGroup p Q) (hk : Nat.card (ConjClasses Q) ≤ K*p^3)
    (N : Subgroup Q) [N.Normal] (hcent : N ≤ Subgroup.center Q)
    (hsize : p^2 ≤ Nat.card N) (π : Kourovka1490.Power.Plane Q p)
    (bad : Finset (ZMod p)) (hbad : K+1+bad.card < p) :
    ∃ t, Admissible π N bad t := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨g,hg⟩ := (((Pair.centralizers hp hQ hk).union (vertical π)).union
    (lines π bad)).avoid hbad
  have hc : Nat.card (Subgroup.centralizer {g}) ≤ p^3 :=
    le_of_not_gt (fun h => hg (Or.inl (Or.inl h)))
  have hu : π.u g ≠ 0 := fun h => hg (Or.inl (Or.inr h))
  have hpow := power_mem hp hQ N hcent hsize hc
  let n := ((π.u g)⁻¹).val
  have hn : (n : ZMod p) = (π.u g)⁻¹ := ZMod.natCast_zmod_val _
  refine ⟨(π.u g)⁻¹ * π.v g, ?_, g^n, ?_, ?_, ?_⟩
  · intro h
    apply hg
    refine Or.inr ⟨_,h,?_⟩
    rw [mul_comm _ (π.u g), ← mul_assoc, mul_inv_cancel₀ hu, one_mul]
  · rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact N.pow_mem hpow n
  · rw [Kourovka1490.Power.coord_pow π.u π.umul, hn, inv_mul_cancel₀ hu]
  · rw [Kourovka1490.Power.coord_pow π.v π.vmul, hn]

/-- Three distinct normalized slopes outside any set of at most three
exceptional slopes, each with a lift whose p-th power belongs to N. -/
theorem three (hQ : IsPGroup p Q) (hk : Nat.card (ConjClasses Q) ≤ K*p^3)
    (hK : K+6 < p)
    (N : Subgroup Q) [N.Normal] (hcent : N ≤ Subgroup.center Q)
    (hsize : p^2 ≤ Nat.card N) (π : Kourovka1490.Power.Plane Q p)
    (bad : Finset (ZMod p)) (hbad : bad.card ≤ 3) :
    ∃ t u v : ZMod p, t ≠ u ∧ t ≠ v ∧ u ≠ v ∧
      Admissible π N bad t ∧ Admissible π N bad u ∧ Admissible π N bad v := by
  classical
  obtain ⟨t,ht⟩ := avoid hQ hk N hcent hsize π bad (by omega)
  have h₁ := card_insert_le t bad
  obtain ⟨u,hu,gu⟩ := avoid hQ hk N hcent hsize π (insert t bad) (by omega)
  have h₂ := card_insert_le u (insert t bad)
  obtain ⟨v,hv,gv⟩ := avoid hQ hk N hcent hsize π (insert u (insert t bad)) (by omega)
  simp only [mem_insert,not_or] at hu hv
  exact ⟨t,u,v,Ne.symm hu.1,Ne.symm hv.2.1,Ne.symm hv.1,ht,⟨hu.2,gu⟩,⟨hv.2.2,gv⟩⟩

end Kourovka1490.Direction
