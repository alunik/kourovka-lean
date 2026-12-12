import Kourovka1489.RunCount

/-!
# Contributions from singleton factors

The indexing of gamma and width starts at zero as in Kourovka1489.
The actual groups in the class count are quotients by lower central terms.
-/

namespace Kourovka1490.Count

open Kourovka1489 Finset

universe u

variable (G : Type u) [Group G] [Finite G] {p i e l b L : ℕ}

private noncomputable def term (i : ℕ) : Finset G :=
  (Set.toFinite (gamma G i : Set G)).toFinset

private theorem mem_term {x : G} : x ∈ term G i ↔ x ∈ gamma G i :=
  Set.Finite.mem_toFinset _

private theorem term_card (i : ℕ) : (term G i).card = Nat.card (gamma G i) := by
  unfold term
  rw [← Set.ncard_eq_toFinset_card, ← Nat.card_coe_set_eq]
  rfl

private theorem term_anti (i : ℕ) : term G (i+1) ⊆ term G i := by
  intro x hx
  exact (mem_term G).mpr (Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ i)
    ((mem_term G).mp hx))

private noncomputable def csize (x : G) := Nat.card (Subgroup.centralizer {x})

/-- A centralizing subgroup below the current layer is strictly smaller
than the centralizer, since the latter also contains the element. -/
theorem centralizer_bound (hp : p.Prime) (hG : IsPGroup p G)
    (hie : i < e) (hcomm : ⁅gamma G i, gamma G e⁆ = ⊥)
    {x : G} (hx : x ∈ gamma G i) (hx' : x ∉ gamma G (i+1)) :
    Nat.card (gamma G e) * p ≤ Nat.card (Subgroup.centralizer {x}) := by
  rw [Subgroup.commutator_comm] at hcomm
  apply Power.subgroup_step hp hG
  refine ⟨(Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcomm).trans
    (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr hx)), ?_⟩
  intro hle
  exact hx' (Subgroup.lowerCentralSeries_antitone _ hie
    (hle (Subgroup.mem_centralizer_singleton_iff.mpr rfl)))

private theorem layer_sum [DecidableEq G] (hp : p.Prime) (hG : IsPGroup p G)
    (hie : i < e) (hcomm : ⁅gamma G i, gamma G e⁆ = ⊥)
    (hstep : Nat.card (gamma G i) = p * Nat.card (gamma G (i+1)))
    (htail : Nat.card (gamma G (i+1)) * Nat.card (gamma G e) = p * Nat.card G) :
    (p-1) * p^2 * Nat.card G ≤ ∑ x ∈ term G i \ term G (i+1), csize G x := by
  have hcard : (term G i \ term G (i+1)).card = (p-1)*Nat.card (gamma G (i+1)) := by
    rw [card_sdiff_of_subset (term_anti G i), term_card, term_card, hstep, Nat.sub_mul, one_mul]
  calc
    _ = (p-1) * (p * Nat.card G) * p := by ring
    _ = (term G i \ term G (i+1)).card * (Nat.card (gamma G e) * p) := by
      rw [hcard, ← htail]
      ring
    _ = ∑ _x ∈ term G i \ term G (i+1), Nat.card (gamma G e) * p := by
      rw [sum_const, smul_eq_mul]
    _ ≤ _ := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨hx, hx'⟩ := mem_sdiff.mp hx
      exact centralizer_bound G hp hG hie hcomm ((mem_term G).mp hx)
        (fun h => hx' ((mem_term G).mpr h))

/-- Every selected term contributes at least (p-1)p² classes. -/
theorem count_interval (hp : p.Prime) (hG : IsPGroup p G)
    (hlb : l ≤ b)
    (ht : ∀ i, l ≤ i → i < b →
      Nat.card (gamma G i) = p * Nat.card (gamma G (i+1)) ∧
      ∃ e, i < e ∧ ⁅gamma G i, gamma G e⁆ = ⊥ ∧
        Nat.card (gamma G (i+1)) * Nat.card (gamma G e) = p * Nat.card G) :
    (b-l) * (p-1) * p^2 ≤ Nat.card (ConjClasses G) := by
  classical
  let := Fintype.ofFinite G
  have hsum (n : ℕ) (hn : l ≤ n) (hun : n ≤ b) :
      (n-l)*((p-1)*p^2*Nat.card G) + (∑ x ∈ term G n, csize G x) ≤
        ∑ x ∈ term G l, csize G x := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      obtain ⟨hstep,e,hie,hcomm,htail⟩ := ht n hn hun
      have h := layer_sum G hp hG hie hcomm hstep htail
      rw [show n+1-l = n-l+1 by omega, add_mul, one_mul, add_assoc]
      refine le_trans (Nat.add_le_add_left ?_ _) (ih (by omega))
      rw [← sum_sdiff (term_anti G n)]
      exact Nat.add_le_add_right h _
  have hb : (∑ x ∈ term G l, csize G x) ≤ Nat.card (ConjClasses G) * Nat.card G := by
    rw [← JZCount.centralizer_sum G]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have h := (hsum b hlb le_rfl).trans hb
  rw [← mul_assoc, ← mul_assoc (b-l)] at h
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := G))
  exact (Nat.le_add_right _ _).trans h

omit [Finite G] in
theorem prefix_commute (hcomm : ⁅gamma G i, gamma G e⁆ ≤ gamma G L) :
    ⁅gamma («prefix» G L) i, gamma («prefix» G L) e⁆ = ⊥ := by
  unfold «prefix»
  rw [← JZSection.quotient_gamma, ← JZSection.quotient_gamma, ← Subgroup.map_commutator,
    Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  exact hcomm

/-- A version for a prefix using the exponents of the lower central quotients. -/
theorem prefix_interval (hp : p.Prime) (hG : IsPGroup p G) (hlb : l ≤ b)
    (ht : ∀ i, l ≤ i → i < b → ∃ e, i < e ∧ e ≤ L ∧
      width G p i = 1 ∧ ⁅gamma G i, gamma G e⁆ ≤ gamma G L ∧
      level G p (i+1) + level G p e + 1 = level G p L) :
    (b-l) * (p-1) * p^2 ≤ Nat.card (ConjClasses («prefix» G L)) := by
  apply count_interval («prefix» G L) hp (hG.to_quotient (gamma G L)) hlb
  intro i hi hib
  obtain ⟨e,hie,heL,hw,hc,he⟩ := ht i hi hib
  have hs := level_succ G p i
  constructor
  · rw [RunCount.prefix_gamma_card G hp hG (i := i) (L := L) (by omega),
      RunCount.prefix_gamma_card G hp hG (i := i+1) (L := L) (by omega), ← pow_succ']
    congr 1
    omega
  · refine ⟨e,hie,prefix_commute G hc,?_⟩
    rw [RunCount.prefix_gamma_card G hp hG (i := i+1) (L := L) (by omega),
      RunCount.prefix_gamma_card G hp hG heL, prefix_card G hp hG L, ← pow_add, ← pow_succ']
    congr 1
    omega

end Kourovka1490.Count
