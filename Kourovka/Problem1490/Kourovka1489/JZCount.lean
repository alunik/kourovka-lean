import Kourovka1489.Series

/-!
# A lower class-count estimate from the lower central series

The elements outside the derived group have a uniform lower bound on their
centralizer orders. Inside it, a whole conjugacy class at a given depth is
contained in a single coset of the next term.
-/

namespace Kourovka1489.JZCount

open Finset
open scoped commutatorElement

universe u

variable (G : Type u) [Group G] [Finite G] {p M : ℕ}

private noncomputable def term (i : ℕ) : Finset G :=
  (Set.toFinite (gamma G i : Set G)).toFinset

private theorem mem_term {x : G} {i : ℕ} : x ∈ term G i ↔ x ∈ gamma G i :=
  Set.Finite.mem_toFinset _

private theorem term_card (i : ℕ) : (term G i).card = Nat.card (gamma G i) := by
  unfold term
  rw [← Set.ncard_eq_toFinset_card, ← Nat.card_coe_set_eq]
  rfl

private theorem term_anti (i : ℕ) : term G (i+1) ⊆ term G i := by
  intro x hx
  exact (mem_term G).mpr (Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ i)
    ((mem_term G).mp hx))

private noncomputable def csize (x : G) : ℕ :=
  Nat.card (Subgroup.centralizer {x})

/-- The sum of all centralizer orders counts ordered commuting pairs. -/
theorem centralizer_sum [Fintype G] :
    (∑ x : G, Nat.card (Subgroup.centralizer {x})) =
      Nat.card (ConjClasses G) * Nat.card G := by
  rw [← card_comm_eq_card_conjClasses_mul_card, Nat.card_congr
    (Equiv.subtypeProdEquivSigmaSubtype (@Commute G _)), Nat.card_sigma]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : (Subgroup.centralizer {x} : Set G) = { y : G | Commute x y } := by
    ext y
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
    exact eq_comm
  exact congrArg (fun s : Set G => Nat.card s) he

private theorem term_zero_sum :
    (∑ x ∈ term G 0, csize G x) = Nat.card (ConjClasses G) * Nat.card G := by
  let := Fintype.ofFinite G
  have ht : term G 0 = univ := by
    ext x
    rw [mem_term]
    simp [gamma]
  rw [ht]
  exact centralizer_sum G

/-- Each conjugate of `x` differs from it by an element of the next term. -/
theorem class_size_bound (i : ℕ) {x : G} (hx : x ∈ gamma G i) :
    Nat.card (conjugatesOf x) ≤ Nat.card (gamma G (i+1)) := by
  have hm (y : conjugatesOf x) : x * y.val⁻¹ ∈ gamma G (i+1) := by
    obtain ⟨a, ha⟩ := isConj_iff.mp y.property
    rw [← ha, conj_inv, ← mul_assoc, ← mul_assoc]
    exact Subgroup.commutator_mem_commutator hx (Subgroup.mem_top a)
  refine Nat.card_le_card_of_injective
    (fun y : conjugatesOf x => (⟨x * y.val⁻¹, hm y⟩ : gamma G (i+1))) ?_
  intro y z h
  have he : x * y.val⁻¹ = x * z.val⁻¹ := congrArg Subtype.val h
  exact Subtype.ext (inv_injective (mul_left_cancel he))

private theorem individual_bound (i : ℕ) {x : G} (hx : x ∈ term G i) :
    Nat.card G ≤ Nat.card (gamma G (i+1)) * csize G x := by
  have h := (Subgroup.centralizer {x}).index_mul_card
  rw [Subgroup.index_centralizer_eq_ncard, ← Nat.card_coe_set_eq] at h
  exact h.symm.le.trans (Nat.mul_le_mul_right _ (class_size_bound G i ((mem_term G).mp hx)))

private theorem layer_sum [DecidableEq G] (hp : p.Prime) (hG : IsPGroup p G) (i : ℕ) :
    (p ^ width G p i - 1) * Nat.card G ≤
      ∑ x ∈ term G i \ term G (i+1), csize G x := by
  have hc : (term G i \ term G (i+1)).card =
      (p ^ width G p i - 1) * Nat.card (gamma G (i+1)) := by
    rw [card_sdiff_of_subset (term_anti G i), term_card, term_card, factor_card G hp hG i,
      Nat.sub_mul, one_mul]
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := gamma G (i+1)))
  calc
    _ = (term G i \ term G (i+1)).card * Nat.card G := by rw [hc]; ring
    _ = ∑ _x ∈ term G i \ term G (i+1), Nat.card G := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact sum_le_sum fun _ hx => individual_bound G i (mem_sdiff.mp hx).1

private theorem sum_inside (hp : p.Prime) (hG : IsPGroup p G)
    (n : ℕ) (hn : 1 ≤ n) :
    (1 + ∑ i ∈ Ico 1 n, (p ^ width G p i - 1)) * Nat.card G ≤
      ∑ x ∈ term G 1, csize G x := by
  classical
  have ht : (∑ i ∈ Ico 1 n, (p ^ width G p i - 1)) * Nat.card G +
      (∑ x ∈ term G n, csize G x) ≤ ∑ x ∈ term G 1, csize G x := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [sum_Ico_succ_top hn, add_mul, add_assoc]
      refine le_trans (Nat.add_le_add_left ?_ _) ih
      rw [← sum_sdiff (term_anti G n)]
      exact Nat.add_le_add_right (layer_sum G hp hG n) _
  have hone : csize G 1 = Nat.card G := by
    have he : Subgroup.centralizer {(1 : G)} = ⊤ := by
      ext x
      simp [Subgroup.mem_centralizer_singleton_iff]
    rw [csize, he, Subgroup.card_top]
  have hb : Nat.card G ≤ ∑ x ∈ term G n, csize G x := by
    rw [← hone]
    exact single_le_sum (f := csize G) (fun _ _ => Nat.zero_le _)
      ((mem_term G).mpr (Subgroup.one_mem _))
  rw [add_mul, one_mul, add_comm]
  exact (Nat.add_le_add_left hb _).trans ht

private theorem outside_size [DecidableEq G] (hp : p.Prime) (hG : IsPGroup p G)
    (hc : 1 ≤ Group.nilpotencyClass G) :
    (p-1) * Nat.card G ≤ p * (term G 0 \ term G 1).card := by
  have hzero : Nat.card (gamma G 0) = Nat.card G := by
    rw [gamma, Subgroup.lowerCentralSeries_zero, Subgroup.card_top]
  have hw : p ≤ p ^ width G p 0 := by
    simpa only [pow_one] using
      Nat.pow_le_pow_right hp.pos (show 1 ≤ width G p 0 from width_pos G hp hG hc)
  have hh : p * Nat.card (gamma G 1) ≤ Nat.card G := by
    rw [← hzero, factor_card G hp hG 0]
    exact Nat.mul_le_mul_right _ hw
  rw [card_sdiff_of_subset (term_anti G 0), term_card, term_card, hzero, Nat.sub_mul,
    one_mul, Nat.mul_sub]
  exact Nat.sub_le_sub_left hh _

/-- The class count with a uniform centralizer bound outside the derived group
and the contributions of the successive layers inside it. -/
theorem class_count_lower (hp : p.Prime) (hG : IsPGroup p G)
    (hc : 1 ≤ Group.nilpotencyClass G)
    (hM : ∀ x : G, M ≤ Nat.card (Subgroup.centralizer {x})) :
    (p-1)*M + p*(1 + ∑ i ∈ Ico 1 (Group.nilpotencyClass G), (p ^ width G p i - 1)) ≤
      p * Nat.card (ConjClasses G) := by
  classical
  let s := term G 0 \ term G 1
  have hs : s.card * M ≤ ∑ x ∈ s, csize G x := by
    calc
      _ = ∑ _x ∈ s, M := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := sum_le_sum fun x _ => hM x
  have ho : (p-1) * M * Nat.card G ≤ p * (∑ x ∈ s, csize G x) := by
    calc
      _ = (p-1) * Nat.card G * M := by ring
      _ ≤ p * s.card * M := Nat.mul_le_mul_right M (outside_size G hp hG hc)
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left p hs
  have hi := Nat.mul_le_mul_left p (sum_inside G hp hG _ hc)
  have h := Nat.add_le_add ho hi
  rw [← mul_add, show (∑ x ∈ s, csize G x) + (∑ x ∈ term G 1, csize G x) =
    ∑ x ∈ term G 0, csize G x from sum_sdiff (term_anti G 0), term_zero_sum] at h
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := G))
  rw [add_mul, mul_assoc p, mul_assoc p]
  exact h

end Kourovka1489.JZCount
