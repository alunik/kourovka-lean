import Hamidoune.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

namespace Hamidoune
open Finset
variable {G : Type*} [Group G] [DecidableEq G]
variable {A B D S : Finset G} {w : G}

/-- Count the cells outside a fixed set, grouped by their product. -/
theorem sum_rep_outside (A B D : Finset G) :
    (∑ z ∈ supp A B with z ∉ D, rep A B z) = outside A B D := by
  refine (sum_card_fiberwise_eq_card_filter (A ×ˢ B)
    ((supp A B).filter (fun z => z ∉ D)) (fun p => p.1 * p.2)).trans ?_
  apply congrArg Finset.card
  apply filter_congr
  intro p hp
  obtain ⟨ha, hb⟩ := mem_product.mp hp
  simp only [mem_filter, mul_mem ha hb, true_and]

/-- Charge one unit to every product, a second unit to every surviving product,
and charge the full multiplicity at the distinguished surviving product. -/
theorem two_support (hs : S ⊆ supp A B)
    (h2 : ∀ z ∈ S, z ∉ D → 2 ≤ rep A B z) (hw : w ∈ S) (hd : w ∉ D) :
    (supp A B).card + S.card + rep A B w ≤ 2 * D.card + outside A B D + 2 := by
  have hD : (∑ z ∈ supp A B, if z ∈ D then 1 else 0 : ℕ) ≤ D.card := by
    rw [← card_filter]
    exact card_le_card (fun _ h => (mem_filter.mp h).2)
  have hS : (∑ z ∈ supp A B, if z ∈ S then 1 else 0 : ℕ) = S.card := by
    rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr hs]
  have hwo : (∑ z ∈ supp A B, if z = w then rep A B w else 0) = rep A B w := by
    simp [hs hw]
  have hwt : (∑ z ∈ supp A B, if z = w then 2 else 0 : ℕ) = 2 := by
    simp [hs hw]
  have ho : (∑ z ∈ supp A B, if z ∉ D then rep A B z else 0) = outside A B D := by
    rw [← sum_filter, sum_rep_outside]
  have hpoint : ∀ z ∈ supp A B,
      1 + (if z ∈ S then 1 else 0) + (if z = w then rep A B w else 0) ≤
        (if z ∈ D then 1 else 0) + (if z ∈ D then 1 else 0) +
        (if z ∉ D then rep A B z else 0) + (if z = w then 2 else 0) := by
    intro z hz
    by_cases he : z = w
    · subst z
      simp [hw, hd, Nat.add_comm]
    have hp : 1 ≤ rep A B z := rep_pos.mpr hz
    by_cases hzd : z ∈ D
    · by_cases hzs : z ∈ S <;> simp [he, hzd, hzs]
    by_cases hzs : z ∈ S
    · have hlarge := h2 z hzs hzd
      simp [he, hzd, hzs, hlarge]
    · simp [he, hzd, hzs, hp]
  have h := Finset.sum_le_sum hpoint
  simp only [sum_add_distrib, hS, hwo, hwt, ho, sum_const, smul_eq_mul, Nat.mul_one] at h
  omega

/-- On taking the fixed set to be the twice-represented products, precisely one
cell is charged for each remaining product. -/
theorem outside_double (A B : Finset G) :
    outside A B ((supp A B).filter (fun z => 2 ≤ rep A B z)) +
      ((supp A B).filter (fun z => 2 ≤ rep A B z)).card = (supp A B).card := by
  let D := (supp A B).filter (fun z => 2 ≤ rep A B z)
  have hsub : D ⊆ supp A B := filter_subset _ _
  have hcount : outside A B D = (supp A B \ D).card := by
    rw [← sum_rep_outside]
    calc
      _ = ∑ _z ∈ supp A B with _z ∉ D, (1 : ℕ) := by
        apply sum_congr rfl
        intro z hz
        obtain ⟨hs, hn⟩ := mem_filter.mp hz
        have hp := rep_pos.mpr hs
        have hl : ¬ 2 ≤ rep A B z := fun h => hn (mem_filter.mpr ⟨hs, h⟩)
        omega
      _ = _ := by
        simp only [sum_const, smul_eq_mul, Nat.mul_one]
        congr 1
        ext z
        simp
  exact (congrArg (· + D.card) hcount).trans (card_sdiff_add_card_eq_card hsub)

end Hamidoune
