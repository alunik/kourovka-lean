import Kourovka1490.Count
import Kourovka1490.CountDensity
import Kourovka1489.NoWindow
import Kourovka1489.InitialWidths

/-!
# Counting at the first two wide factors

Only three wide factors need tracking here, including the abelianization.
In particular the density estimate needs no bound on the full coclass.
-/

namespace Kourovka1490.Count

open Kourovka1489 Finset

universe u

variable (G : Type u) [Group G] [Finite G] {p m a j r : ℕ}

omit [Finite G] in
theorem three_wide (hs : ∀ i, 1 ≤ i → i < j-1 → width G p i = 1)
    (ht : ∀ i, j ≤ i → i < r-1 → width G p i = 1) :
    (wideBefore G p r).card ≤ 3 := by
  have sub : wideBefore G p r ⊆ ({0,j-1,r-1} : Finset ℕ) := by
    intro i hi
    obtain ⟨hi, hw⟩ := mem_filter.mp hi
    have hir := mem_range.mp hi
    simp only [mem_insert,mem_singleton]
    by_contra! hn
    by_cases h : i < j-1
    · have := hs i (by omega) h
      omega
    · have := ht i (by omega) (by omega)
      omega
  have h₂ := card_insert_le (j-1) ({r-1} : Finset ℕ)
  rw [card_singleton] at h₂
  exact (card_le_card sub).trans
    ((card_insert_le 0 ({j-1,r-1} : Finset ℕ)).trans (by omega))

theorem large_prime (hpoly : 25*(6*a+8)^2 < p) : 6*a+60 < p := by
  have h : 6*a+8 ≤ (6*a+8)^2 := le_self_pow₀ (by omega) (by decide)
  omega

/-- Uniform bounds on a quotient ending at one of the first three wide factors. -/
theorem early_prefix (hp : p.Prime) (hg : Nat.card G = p^m)
    (hk : Nat.card (ConjClasses G) = Hall.count p m a)
    (hlarge : 2*3+6*a+4+4*kernelBudget 3 < p) (hpoly : 25*(6*a+8)^2 < p)
    (hr : 2 ≤ r) (hc : r ≤ Group.nilpotencyClass G)
    (hd : 2 ≤ width G p (r-1)) (hN : (wideBefore G p r).card ≤ 3) :
    r ≤ 54*p ∧ Nat.card (ConjClasses («prefix» G r)) ≤ (55+a+1)*p^3 ∧
      width G p (r-1) = 2 := by
  have hG : IsPGroup p G := IsPGroup.of_card hg
  obtain ⟨f,hf⟩ := profile_exists G hall_law hp hG
  have hend := profile_last G hp hg hf hk
  have eq : r-1+1 = r := by omega
  have hp' := large_prime hpoly
  have hb := tracked_positions G hp hG hf hend hlarge hpoly
    (j := r-1) (by omega) hd (by rwa [eq])
  rw [eq] at hb
  change r ≤ 54*p at hb
  have hl := tracked_level G hp hG hf hend hc
  have hcount := tracked_count G hp hG hf hend hc (C := 55) (by omega)
  have hsmall : Nat.card (ConjClasses («prefix» G r)) < p^4 := by
    rw [pow_succ' p 3]
    exact hcount.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hp.pos _))
  have hu := width_add_one_le_three G hp hG (i := r-1) (by omega) (by omega)
    (by rwa [eq])
  exact ⟨hb,hcount,le_antisymm hu hd⟩

/-- The first wide degree after the abelianization is strictly below 3p/2. -/
theorem first_position (hp : p.Prime) (hg : Nat.card G = p^m)
    (hk : Nat.card (ConjClasses G) = Hall.count p m a)
    (hlarge : 2*3+6*a+4+4*kernelBudget 3 < p) (hpoly : 25*(6*a+8)^2 < p)
    (hj : 2 ≤ j) (hc : j ≤ Group.nilpotencyClass G)
    (hs : ∀ i, 1 ≤ i → i < j-1 → width G p i = 1)
    (hd : 2 ≤ width G p (j-1)) :
    2*j < 3*p ∧ width G p (j-1) = 2 := by
  have hN := three_wide G (r := j) hs (by intro i hi hi'; omega)
  obtain ⟨hb,_,hw⟩ := early_prefix G hp hg hk hlarge hpoly hj hc hd hN
  refine ⟨?_,hw⟩
  by_contra! hlong
  have hp' := large_prime hpoly
  have hG : IsPGroup p G := IsPGroup.of_card hg
  obtain ⟨f,hf⟩ := profile_exists G hall_law hp hG
  have hend := profile_last G hp hg hf hk
  have ho : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  have hu : 2*j < 3*p^2 := by
    have h := Nat.mul_lt_mul_of_pos_right (show 108 < 3*p by omega) hp.pos
    rw [mul_assoc, ← pow_two] at h
    omega
  have eq : j-1+1 = j := by omega
  apply no_window G hp hG ho hf hend hlarge (j-1) 1 (by omega) hd
    (by rw [eq]; exact hN) le_rfl (by decide) (by rw [pow_one,eq]; exact hlong)
    (by rw [eq]; exact hu)
  intro i hi hi'
  rw [pow_one] at hi
  exact hs i (by omega) hi'

/-- The second wide degree is isolated and has width two. -/
theorem second_position (hp : p.Prime) (hg : Nat.card G = p^m)
    (hk : Nat.card (ConjClasses G) = Hall.count p m a)
    (hlarge : 2*3+6*a+4+4*kernelBudget 3 < p) (hpoly : 25*(6*a+8)^2 < p)
    (hj : 4*a+6 < j) (hr : j < r) (hc : r ≤ Group.nilpotencyClass G)
    (hfirst : width G p 0 = 2)
    (hs : ∀ i, 1 ≤ i → i < j-1 → width G p i = 1)
    (hd : 2 ≤ width G p (j-1))
    (ht : ∀ i, j ≤ i → i < r-1 → width G p i = 1)
    (hrd : 2 ≤ width G p (r-1)) :
    j+4 ≤ r ∧ width G p (r-1) = 2 ∧
      Nat.card (ConjClasses («prefix» G r)) ≤ (55+a+1)*p^3 := by
  have hp' := large_prime hpoly
  obtain ⟨_,hwj⟩ := first_position G hp hg hk hlarge hpoly
    (j := j) (by omega) (by omega) hs hd
  obtain ⟨_,hcount,hwr⟩ := early_prefix G hp hg hk hlarge hpoly
    (r := r) (by omega) hc hrd (three_wide G hs ht)
  exact ⟨second_gap G hp (by omega) hg hk hj hr hfirst hs hwj ht hwr,hwr,hcount⟩

/-- At the second wide factor after the abelianization, the quotient at
degree p+1 has a strict excess of p-th roots of unity. -/
theorem second_density (hp : p.Prime) (hg : Nat.card G = p^m)
    (hk : Nat.card (ConjClasses G) = Hall.count p m a)
    (hlarge : 2*3+6*a+4+4*kernelBudget 3 < p) (hpoly : 25*(6*a+8)^2 < p)
    (hr : p < r) (hc : r ≤ Group.nilpotencyClass G) (hfirst : width G p 0 = 2)
    (hs : ∀ i, 1 ≤ i → i < p-1 → width G p i = 1)
    (hd : 2 ≤ width G p (p-1))
    (ht : ∀ i, p ≤ i → i < r-1 → width G p i = 1)
    (hrd : 2 ≤ width G p (r-1)) :
    p+4 ≤ r ∧ 2 * Nat.card («prefix» G (p+1)) <
      p * Nat.card {x : «prefix» G (p+1) // x^p = 1} := by
  have hp' := large_prime hpoly
  obtain ⟨gap,hw,hcount⟩ := second_position G hp hg hk hlarge hpoly
    (j := p) (by omega) hr hc hfirst hs hd ht hrd
  exact ⟨gap,prefix_density G hp (IsPGroup.of_card hg) hcount (by omega)
    (i := p+1) (by omega) hw⟩

end Kourovka1490.Count
