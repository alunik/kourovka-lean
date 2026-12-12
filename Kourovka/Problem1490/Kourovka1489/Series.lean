import Kourovka1489.Statement

/-!
# The coclass as a sum over the genuine lower central series

We number the factors from zero. The factor of index i in this file is
gamma_(i+1) / gamma_(i+2) in the paper.
-/
namespace Kourovka1489

universe u

open Finset

variable (G : Type u) [Group G]

abbrev gamma (i : ℕ) : Subgroup G := (⊤ : Subgroup G).lowerCentralSeries i

noncomputable def weight (p i : ℕ) : ℕ := Nat.log p (Nat.card (gamma G i))

noncomputable def width (p i : ℕ) : ℕ := weight G p i - weight G p (i+1)

theorem gamma_lt [Group.IsNilpotent G] {i : ℕ} (hi : i < Group.nilpotencyClass G) :
    gamma G (i+1) < gamma G i := by
  refine lt_of_le_of_ne (Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ i)) ?_
  intro eq
  have stable (k : ℕ) : gamma G (i+k) = gamma G i := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change ⁅gamma G (i+k), (⊤ : Subgroup G)⁆ = gamma G i
      rw [ih]
      exact eq
  have bot : gamma G i = ⊥ := by
    rw [← stable (Group.nilpotencyClass G - i), Nat.add_sub_of_le hi.le]
    exact Subgroup.lowerCentralSeries_nilpotencyClass
  exact (Nat.not_le.mpr hi) (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp bot)

variable [Finite G] {p m : ℕ}

theorem weight_anti (p : ℕ) : Antitone (weight G p) := by
  intro i j hij
  exact Nat.log_mono_right (Subgroup.card_le_of_le (Subgroup.lowerCentralSeries_antitone _ hij))

theorem gamma_card (hp : p.Prime) (hG : IsPGroup p G) (i : ℕ) :
    Nat.card (gamma G i) = p ^ weight G p i := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,hk⟩ := (hG.to_subgroup (gamma G i)).exists_card_eq
  unfold weight
  rw [hk, Nat.log_pow hp.one_lt]

theorem factor_card (hp : p.Prime) (hG : IsPGroup p G) (i : ℕ) :
    Nat.card (gamma G i) = p ^ width G p i * Nat.card (gamma G (i+1)) := by
  rw [gamma_card G hp hG i, gamma_card G hp hG (i+1), ← pow_add]
  exact congrArg (p ^ ·) (Nat.sub_add_cancel (weight_anti G p (Nat.le_succ i))).symm

theorem width_pos (hp : p.Prime) (hG : IsPGroup p G) {i : ℕ}
    (hi : i < Group.nilpotencyClass G) : 0 < width G p i := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := hG.isNilpotent
  have h := Subgroup.card_lt_of_lt (gamma_lt G hi)
  rw [gamma_card G hp hG i] at h
  exact Nat.sub_pos_of_lt (Nat.log_lt_of_lt_pow Nat.card_pos.ne' h)

theorem sum_width_aux (p b : ℕ) :
    (∑ i ∈ range b, width G p i) + weight G p b = weight G p 0 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ, add_assoc, width, Nat.sub_add_cancel (weight_anti G p (Nat.le_succ b))]
    exact ih

theorem sum_width (hp : p.Prime) (hm : Nat.card G = p ^ m) :
    (∑ i ∈ range (Group.nilpotencyClass G), width G p i) = m := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := (IsPGroup.of_card hm).isNilpotent
  have h := sum_width_aux G p (Group.nilpotencyClass G)
  simpa only [weight, gamma, Subgroup.lowerCentralSeries_nilpotencyClass,
    Subgroup.lowerCentralSeries_zero, Subgroup.card_bot, Subgroup.card_top, hm,
    Nat.log_one_right, Nat.log_pow hp.one_lt, add_zero] using h

theorem coclass_sum (hp : p.Prime) (hm : Nat.card G = p ^ m) :
    m = Group.nilpotencyClass G +
      ∑ i ∈ range (Group.nilpotencyClass G), (width G p i - 1) := by
  have e : (∑ i ∈ range (Group.nilpotencyClass G), (1 + (width G p i - 1))) = m := by
    refine Eq.trans (sum_congr rfl ?_) (sum_width G hp hm)
    intro i hi
    have h := width_pos G hp (IsPGroup.of_card hm) (mem_range.mp hi)
    omega
  simpa only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_range] using e.symm

noncomputable def wide (p : ℕ) : Finset ℕ :=
  (range (Group.nilpotencyClass G)).filter (fun i => 2 ≤ width G p i)

theorem coclass_bound_of_widths (hp : p.Prime) (hm : Nat.card G = p ^ m)
    {b r : ℕ} (hw : ∀ i ∈ wide G p, width G p i ≤ b+1) (hn : (wide G p).card ≤ r) :
    m ≤ Group.nilpotencyClass G + r*b := by
  conv_lhs => rw [coclass_sum G hp hm]
  apply Nat.add_le_add_left
  calc
    _ = ∑ i ∈ wide G p, (width G p i - 1) := by
      symm
      unfold wide
      apply sum_subset (filter_subset _ _)
      intro i hi hni
      have h : ¬ 2 ≤ width G p i := fun h => hni (mem_filter.mpr ⟨hi,h⟩)
      omega
    _ ≤ ∑ _i ∈ wide G p, b := sum_le_sum fun i hi => Nat.sub_le_iff_le_add.mpr (hw i hi)
    _ = (wide G p).card*b := by simp
    _ ≤ r*b := Nat.mul_le_mul_right b hn

end Kourovka1489
