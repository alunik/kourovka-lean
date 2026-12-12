import Caprace.TreeStats
import Caprace.Enumeration
import Caprace.Lists

/-! Finite first-crossing argument. The set X will consist of the successful
retained nodes of word length at most R for one realization of the forest.
All weights are nonnegative. -/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace Caprace.Stopping

variable {α : Type*} (X : Finset α) (ht : α → ℕ) (w : α → ℝ) (ε : ℝ)

def below (k : ℕ) := X.filter (fun t => ht t < k)

def levelSum (k : ℕ) := ∑ t ∈ below X ht k, w t

def counted := X.filter (fun t => levelSum X ht w (ht t) ≤ ε)

def eligible := X.filter (fun t => levelSum X ht w (ht t + 1) ≤ ε)

variable {X ht w ε}

theorem level_mono (X : Finset α) (ht : α → ℕ) (hw : ∀ t, 0 ≤ w t) :
    Monotone (levelSum X ht w) := by
  intro k j h
  apply sum_le_sum_of_subset_of_nonneg
  · intro t ht
    exact mem_filter.mpr ⟨(mem_filter.mp ht).1, lt_of_lt_of_le (mem_filter.mp ht).2 h⟩
  · exact fun t _ _ => hw t

theorem eligible_of_shorter {t u : α}
    (hw : ∀ x, 0 ≤ w x) (hc : t ∈ counted X ht w ε)
    (hu : u ∈ X) (h : ht u < ht t) : u ∈ eligible X ht w ε :=
  mem_filter.mpr ⟨hu, (level_mono X ht hw h).trans (mem_filter.mp hc).2⟩

theorem eligible_mass (X : Finset α) (ht : α → ℕ) (hw : ∀ x, 0 ≤ w x)
    (he : 0 ≤ ε) : ∑ t ∈ eligible X ht w ε, w t ≤ ε := by
  by_cases h : (eligible X ht w ε).Nonempty
  · obtain ⟨t, ht', hm⟩ := exists_max_image _ ht h
    refine le_trans ?_ (mem_filter.mp ht').2
    apply sum_le_sum_of_subset_of_nonneg
    · intro u hu
      exact mem_filter.mpr ⟨(mem_filter.mp hu).1, Nat.lt_succ_of_le (hm u hu)⟩
    · exact fun u _ _ => hw u
  · simpa [not_nonempty_iff_eq_empty.mp h] using he

/-- Once the level threshold is crossed, the stopped total already exceeds
the threshold, even when many successes appear at exactly the same height. -/
theorem no_crossing (hw : ∀ x, 0 ≤ w x)
    (h : ∑ t ∈ counted X ht w ε, w t ≤ ε) : ∀ t ∈ X, w t ≤ ε := by
  have hc (t : α) (ht' : t ∈ X) : t ∈ counted X ht w ε := by
    by_contra bad
    have hn : (X \ counted X ht w ε).Nonempty := ⟨t, mem_sdiff.mpr ⟨ht',bad⟩⟩
    obtain ⟨u, hu, hm⟩ := exists_min_image _ ht hn
    have hs : below X ht (ht u) ⊆ counted X ht w ε := by
      intro x hx
      by_contra hh
      exact (not_le.mpr (mem_filter.mp hx).2) (hm x (mem_sdiff.mpr ⟨(mem_filter.mp hx).1,hh⟩))
    exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,
      (sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => hw x)).trans h⟩)
  intro t ht'
  exact (single_le_sum (fun x _ => hw x) (hc t ht')).trans h

/-- A small total on the good part of a finite space yields one good
environment with small stopped mass. We take unnormalised sums. -/
theorem pick_environment {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (X : Ω → Finset α) (ht : α → ℕ) (hw : ∀ x, 0 ≤ w x) (he : 0 < ε)
    (regular : Finset Ω)
    (hr : (Fintype.card Ω : ℝ) / 2 ≤ regular.card)
    (h : ∑ ω ∈ regular, ∑ t ∈ counted (X ω) ht w ε, w t <
       (Fintype.card Ω : ℝ) * ε / 2) :
    ∃ ω ∈ regular, ∀ t ∈ X ω, w t ≤ ε := by
  by_contra! bad
  have hle : ∑ _ω ∈ regular, ε ≤
      ∑ ω ∈ regular, ∑ t ∈ counted (X ω) ht w ε, w t := by
    apply sum_le_sum
    intro ω hω
    by_contra! hl
    obtain ⟨t, ht', hgt⟩ := bad ω hω
    exact (not_lt_of_ge (no_crossing hw hl.le t ht')) hgt
  rw [sum_const, nsmul_eq_mul] at hle
  nlinarith [mul_le_mul_of_nonneg_right hr he.le]

end Caprace.Stopping
