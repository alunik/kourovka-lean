import Kourovka1489.JZSection

/-!
Lower central depth bounds for a normal subgroup of small relative index.
-/

namespace Kourovka1489.JZSection

open Subgroup
open scoped commutatorElement

universe u

variable {G : Type u} [Group G] [Finite G] {p i r : ℕ}

/-- The relative index bound in the ambient lower central term yields the
corresponding lower central inclusion, by passing to the quotient. -/
theorem gamma_le_of_relIndex (hp : p.Prime) (hg : IsPGroup p G)
    (E : Subgroup G) [E.Normal] (hi : E.relIndex (gamma G i) ≤ p ^ r) :
    gamma G (i + r) ≤ E := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent (G ⧸ E) := (hg.to_quotient E).isNilpotent
  rw [relIndex_eq_card_map, quotient_gamma] at hi
  have hc := class_le_of_gamma_card_le hp (hg.to_quotient E) i r hi
  have hbot : gamma (G ⧸ E) (i + r) = ⊥ :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hc
  rwa [← quotient_gamma, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot

/-- An index at most p in a p-group is a divisor of p. -/
theorem relIndex_dvd_prime (hp : p.Prime) (hg : IsPGroup p G)
    (B D : Subgroup G) (hi : B.relIndex D ≤ p) : B.relIndex D ∣ p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := (hg.to_subgroup D).exists_card_eq
  have hd := B.relIndex_dvd_card D
  rw [hk] at hd
  obtain ⟨n, _, hn⟩ := (Nat.dvd_prime_pow hp).mp hd
  have h1 : p ^ n ≤ p ^ 1 := by rw [← hn, pow_one]; exact hi
  rw [Nat.pow_le_pow_iff_right hp.one_lt] at h1
  exact (Nat.dvd_prime_pow hp).mpr ⟨n, h1, hn⟩ |>.trans (by rw [pow_one])

omit [Finite G] in
/-- If D/B has order dividing p, commutators in D vanish modulo any
smaller normal subgroup M modulo which B is central in D. -/
theorem commutator_le_of_cyclic (hp : p.Prime) (D B M : Subgroup G)
    [B.Normal] [M.Normal] (hmb : M ≤ B) (hd : B.relIndex D ∣ p)
    (hc : ⁅D, B⁆ ≤ M) : ⁅D, D⁆ ≤ M := by
  let : Fact p.Prime := ⟨hp⟩
  let U := M.subgroupOf D
  let V := B.subgroupOf D
  have huv : U ≤ V := fun _ h => hmb h
  let f : D ⧸ U →* D ⧸ V := QuotientGroup.map U V (MonoidHom.id _) huv
  have hcard : Nat.card (D ⧸ V) ∣ p := hd
  let : IsCyclic (D ⧸ V) := isCyclic_of_card_dvd_prime hcard
  have hk : f.ker ≤ Subgroup.center (D ⧸ U) := by
    intro g hg
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective U g
    have hb : (b : G) ∈ B := (QuotientGroup.eq_one_iff (N := V) b).mp hg
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective U y
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact hc (Subgroup.commutator_mem_commutator a.property hb)
  have hh : IsMulCommutative (D ⧸ U) := f.isMulCommutative_of_isCyclic_of_ker_le_center hk
  rw [← D.map_subtype_commutator, Subgroup.map_le_iff_le_comap]
  exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hh

/-- If the previous lower central inclusion fails by one step, then the
first term modulo the next and E has order at most p. -/
theorem first_index_le (hp : p.Prime) (hg : IsPGroup p G)
    (E : Subgroup G) [E.Normal] (hle : E ≤ gamma G i)
    (hi : E.relIndex (gamma G i) ≤ p ^ (i + 1)) (hprev : ¬gamma G (i + i) ≤ E) :
    (E ⊔ gamma G (i + 1) : Subgroup G).relIndex (gamma G i) ≤ p := by
  let : Fact p.Prime := ⟨hp⟩
  let hq := hg.to_quotient E
  let : Group.IsNilpotent (G ⧸ E) := hq.isNilpotent
  let B := E ⊔ gamma G (i + 1)
  have he : E ≤ B := le_sup_left
  have hb : B ≤ gamma G i :=
    sup_le hle (Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ _))
  have hclass : i + i < Group.nilpotencyClass (G ⧸ E) := by
    by_contra! h
    have hz : gamma (G ⧸ E) (i + i) = ⊥ :=
      Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr h
    rw [← quotient_gamma, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hz
    exact hprev hz
  have hcard := gamma_card (G ⧸ E) hp hq (i + 1)
  have hlen := class_le_of_gamma_card_le hp hq _ _ hcard.le
  have hlow : p ^ i ≤ E.relIndex B := by
    rw [relIndex_eq_card_map]
    have hm : gamma G (i + 1) ≤ B := le_sup_right
    apply le_trans _ (Subgroup.card_le_of_le
      (Subgroup.map_mono (f := QuotientGroup.mk' E) hm))
    rw [quotient_gamma, hcard, Nat.pow_le_pow_iff_right hp.one_lt]
    omega
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hp.pos i)
  calc
    _ ≤ E.relIndex B * B.relIndex (gamma G i) := Nat.mul_le_mul_right _ hlow
    _ = E.relIndex (gamma G i) := Subgroup.relIndex_mul_relIndex _ _ _ he hb
    _ ≤ p ^ (i + 1) := hi
    _ = _ := pow_succ _ _


/-- The self-commutator of the lower central term already lies in the
commutator of E with the ambient group. -/
theorem commutator_depth (hp : p.Prime) (hg : IsPGroup p G)
    (E : Subgroup G) [E.Normal] (hle : E ≤ gamma G i)
    (hi : E.relIndex (gamma G i) ≤ p ^ (i + 1)) :
    ⁅gamma G i, gamma G i⁆ ≤ ⁅E, (⊤ : Subgroup G)⁆ := by
  by_cases hprev : gamma G (i + i) ≤ E
  · exact (Power.gamma_comm G i i).trans (Subgroup.commutator_mono_left hprev)
  · have hfirst := first_index_le hp hg E hle hi hprev
    have htail : gamma G (i + (i + 1)) ≤ E := gamma_le_of_relIndex hp hg E hi
    apply commutator_le_of_cyclic hp _ (E ⊔ gamma G (i + 1)) _
      ((Subgroup.commutator_le_left _ _).trans le_sup_left)
      (relIndex_dvd_prime hp hg _ _ hfirst)
    rw [Subgroup.commutator_sup_left, Subgroup.commutator_comm (gamma G i) E]
    exact sup_le (Subgroup.commutator_mono_right le_top)
      ((Power.gamma_comm G i (i + 1)).trans (Subgroup.commutator_mono_left htail))

omit [Finite G] in
/-- An inclusion modulo the commutator with the ambient group lifts to
an actual inclusion when the ambient group is nilpotent. -/
theorem le_of_le_sup_commutator [Group.IsNilpotent G] (E U : Subgroup G) [U.Normal]
    (h : E ≤ U ⊔ ⁅E, (⊤ : Subgroup G)⁆) : E ≤ U := by
  have aux (n : ℕ) : E ≤ U ⊔ gamma G n := by
    induction n with
    | zero => exact le_sup_of_le_right le_top
    | succ n ih =>
      apply h.trans
      apply sup_le le_sup_left
      apply (Subgroup.commutator_mono_left ih).trans
      rw [Subgroup.commutator_sup_right]
      exact sup_le_sup (Subgroup.commutator_le_left _ _) le_rfl
  have hf := aux (Group.nilpotencyClass G)
  rwa [gamma, Subgroup.lowerCentralSeries_nilpotencyClass, sup_bot_eq] at hf


end Kourovka1489.JZSection
