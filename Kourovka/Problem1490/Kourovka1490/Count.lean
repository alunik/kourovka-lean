import Kourovka1490.CountCore
import Kourovka1489.QuotientLaw

/-!
# Counting near the first two doubles

The parameters j and r are the one-based degrees in the written proof.
The lower central terms gamma G i and the widths use zero-based indices.
We use Hall's bound directly for both prefixes, keeping the same threshold.
-/

namespace Kourovka1490.Count

open Kourovka1489

universe u

variable (G : Type u) [Group G] [Finite G] {p m a j r n b : ℕ}

/-- Up to the first double the level exceeds its index by one. -/
theorem single_level (hfirst : width G p 0 = 2)
    (hs : ∀ i, 1 ≤ i → i < j-1 → width G p i = 1)
    (i : ℕ) (hi : 1 ≤ i) (hij : i < j) : level G p i = i+1 := by
  induction i, hi using Nat.le_induction with
  | base =>
    have hz : level G p 0 = 0 := Nat.sub_self _
    change level G p (0+1) = 1+1
    rw [level_succ, hz, hfirst]
  | succ i hi ih =>
    rw [level_succ, hs i hi (by omega), ih (by omega)]

theorem first_level (hj : 2 ≤ j) (hfirst : width G p 0 = 2)
    (hs : ∀ i, 1 ≤ i → i < j-1 → width G p i = 1)
    (hd : width G p (j-1) = 2) : level G p j = j+2 := by
  have h := level_succ G p (j-1)
  have := single_level G hfirst hs (j-1) (by omega) (by omega)
  rw [show j-1+1 = j by omega] at h
  omega

theorem second_level (hj : 2 ≤ j) (hr : j < r) (hfirst : width G p 0 = 2)
    (hs : ∀ i, 1 ≤ i → i < j-1 → width G p i = 1)
    (hd : width G p (j-1) = 2)
    (ht : ∀ i, j ≤ i → i < r-1 → width G p i = 1)
    (hrd : width G p (r-1) = 2) : level G p r = r+3 := by
  have middle (i : ℕ) (hi : j ≤ i) (hir : i < r) : level G p i = i+2 := by
    induction i, hi using Nat.le_induction with
    | base => exact first_level G hj hfirst hs hd
    | succ i hi ih =>
      rw [level_succ, ht i hi (by omega), ih (by omega)]
  have h := level_succ G p (r-1)
  have := middle (r-1) (by omega) (by omega)
  rw [show r-1+1 = r by omega] at h
  omega

/-- A common numerical estimate. If the half order exponent exceeds the
number of counted singleton layers by at most five, there are at most
two times the abundance plus one such layers. -/
theorem hall_bound (hp5 : 5 ≤ p) (hm : m/2 ≤ n+5)
    (hn : n * (p-1) * p^2 ≤ Hall.count p m b) : n ≤ 2*b+1 := by
  have hp2 : p < p^2 := by nlinarith
  have he : p^(m%2) ≤ p := by
    simpa only [pow_one] using
      Nat.pow_le_pow_right (show 0 < p by omega) (show m%2 ≤ 1 by omega)
  have hu : Hall.count p m b ≤ (m/2+b*(p-1))*p^2+p := by
    have h1 := Nat.mul_le_mul_left (m/2) (Nat.sub_le (p^2) 1)
    have h2 := Nat.mul_le_mul_right (p-1) (Nat.mul_le_mul_left b (Nat.sub_le (p^2) 1))
    unfold Hall.count HallCount
    rw [add_mul (m/2) (b*(p-1)), mul_right_comm b (p-1)]
    omega
  have hh : n*(p-1) ≤ m/2 + b*(p-1) := by
    by_contra! hf
    have h := Nat.mul_le_mul_right (p^2)
      (show m/2+b*(p-1)+1 ≤ n*(p-1) from hf)
    rw [add_mul _ 1, one_mul] at h
    omega
  by_contra! hf
  have ha := Nat.mul_le_mul_left b (show p-1 ≤ 2*(p-2) by omega)
  have hb := Nat.mul_le_mul_right (p-2) (show 2*b+2 ≤ n by omega)
  rw [add_mul, mul_comm 2 b, mul_assoc b 2] at hb
  have hc : n*(p-1) = n*(p-2)+n := by
    rw [show p-1 = p-2+1 by omega, mul_add, mul_one]
  omega

/-- Quotient monotonicity lets the same abundance bound be used at any prefix. -/
theorem prefix_bound (hp : p.Prime) (hp5 : 5 ≤ p) (hg : Nat.card G = p^m)
    (hk : Nat.card (ConjClasses G) = Hall.count p m a)
    {L : ℕ} (hl : level G p L / 2 ≤ n+5)
    (hn : n*(p-1)*p^2 ≤ Nat.card (ConjClasses («prefix» G L))) :
    n ≤ 2*a+1 := by
  obtain ⟨w,b,hb,hw,hq⟩ := quotient_abundance hp hg hk (gamma G L)
  have hw' : w = level G p L :=
    Nat.pow_right_injective hp.two_le (hw.symm.trans (prefix_card G hp (IsPGroup.of_card hg) L))
  subst w
  have := hall_bound hp5 hl (hn.trans_eq hq)
  omega

/-- The extra vanishing diagonal at the first double forces a bound
depending only on the abundance. No parity premise is needed here. -/
theorem first_bound (hp : p.Prime) (hp5 : 5 ≤ p) (hg : Nat.card G = p^m)
    (hk : Nat.card (ConjClasses G) = Hall.count p m a)
    (hj : 7 ≤ j) (hfirst : width G p 0 = 2)
    (hs : ∀ i, 1 ≤ i → i < j-1 → width G p i = 1)
    (hd : width G p (j-1) = 2) (hnext : width G p j = 1)
    (hcomm : ∀ i, 1 ≤ i → i < (j-1)/2 →
      ⁅gamma G i, gamma G (j-i-1)⁆ ≤ gamma G (j+1)) :
    j ≤ 4*a+6 := by
  have hL : level G p (j+1) = j+3 := by
    rw [level_succ, first_level G (by omega) hfirst hs hd, hnext]
  have hc : ((j-1)/2-1)*(p-1)*p^2 ≤ Nat.card (ConjClasses («prefix» G (j+1))) := by
    apply prefix_interval G hp (IsPGroup.of_card hg) (l := 1) (b := (j-1)/2) (by omega)
    intro i hi hib
    refine ⟨j-i-1,by omega,by omega,hs i hi (by omega),hcomm i hi hib,?_⟩
    rw [single_level G hfirst hs (i+1) (by omega) (by omega),
      single_level G hfirst hs (j-i-1) (by omega) (by omega), hL]
    omega
  have := prefix_bound G hp hp5 hg hk (L := j+1) (n := (j-1)/2-1) (by omega) hc
  omega

/-- If the second double is close to the first, we can count through
depth floor(r/2), keeping the loss in the half order exponent at most five. -/
theorem second_gap (hp : p.Prime) (hp5 : 5 ≤ p) (hg : Nat.card G = p^m)
    (hk : Nat.card (ConjClasses G) = Hall.count p m a)
    (hj : 4*a+6 < j) (hr : j < r) (hfirst : width G p 0 = 2)
    (hs : ∀ i, 1 ≤ i → i < j-1 → width G p i = 1)
    (hd : width G p (j-1) = 2)
    (ht : ∀ i, j ≤ i → i < r-1 → width G p i = 1)
    (hrd : width G p (r-1) = 2) : j+4 ≤ r := by
  by_contra! hsmall
  have hL := second_level G (by omega) hr hfirst hs hd ht hrd
  have hc : (r/2-(r-j))*(p-1)*p^2 ≤ Nat.card (ConjClasses («prefix» G r)) := by
    apply prefix_interval G hp (IsPGroup.of_card hg) (l := r-j) (b := r/2) (by omega)
    intro i hi hib
    refine ⟨r-i-1,by omega,by omega,hs i (by omega) (by omega),?_,?_⟩
    · exact (Power.gamma_comm G i (r-i-1)).trans
        (Subgroup.lowerCentralSeries_antitone _ (by omega))
    · rw [single_level G hfirst hs (i+1) (by omega) (by omega),
        single_level G hfirst hs (r-i-1) (by omega) (by omega), hL]
      omega
  have := prefix_bound G hp hp5 hg hk (L := r) (n := r/2-(r-j)) (by omega) hc
  omega

end Kourovka1490.Count
