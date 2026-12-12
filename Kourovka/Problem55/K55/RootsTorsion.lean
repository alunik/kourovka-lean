import Mathlib.Algebra.Ring.GeomSum
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
If the difference between a unit and one is both nilpotent and additively
torsion, the unit has finite multiplicative order. An iterated geometric sum
gives a direct bound and avoids divisibility of binomial coefficients.
-/

namespace K55

variable {R : Type*} [CommRing R] {x : R} {n : ℕ}

/-- Each raising to the annihilating exponent gains another factor of x − 1. -/
theorem sub_one_pow_dvd_of_nsmul_eq_zero (ht : n • (x - 1) = 0) (k : ℕ) :
    (x - 1) ^ k ∣ x ^ (n ^ k) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let y := x ^ (n ^ k)
    have hy : x - 1 ∣ y - 1 := sub_one_dvd_pow_sub_one x (n ^ k)
    have ht' : (n : R) * (y - 1) = 0 := by
      obtain ⟨b, hb⟩ := hy
      rw [hb, ← mul_assoc, ← nsmul_eq_mul, ht, zero_mul]
    have hd : x - 1 ∣ ∑ i ∈ Finset.range n, (y ^ i - 1) :=
      Finset.dvd_sum fun i _ ↦ hy.trans (sub_one_dvd_pow_sub_one y i)
    have ha := mul_dvd_mul hd ih
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at ha
    rw [pow_succ', pow_succ, pow_mul]
    change (x - 1) * (x - 1) ^ k ∣ y ^ n - 1
    change (x - 1) * (x - 1) ^ k ∣ ((∑ i ∈ Finset.range n, y ^ i) - n) * (y - 1) at ha
    rwa [sub_mul _ (n : R) (y - 1), geom_sum_mul, ht', sub_zero] at ha

/-- The bound is explicit, and works even in a ring of positive characteristic. -/
theorem pow_eq_one_of_nilpotent_torsion {k : ℕ} (hk : (x - 1) ^ k = 0)
    (ht : n • (x - 1) = 0) : x ^ (n ^ k) = 1 := by
  have hd := sub_one_pow_dvd_of_nsmul_eq_zero ht k
  rwa [hk, zero_dvd_iff, sub_eq_zero] at hd

theorem isOfFinOrder_of_nilpotent_torsion (hx : IsNilpotent (x - 1))
    (hn : 0 < n) (ht : n • (x - 1) = 0) : IsOfFinOrder x := by
  obtain ⟨k, hk⟩ := hx
  exact isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n ^ k, pow_pos hn _, pow_eq_one_of_nilpotent_torsion hk ht⟩

end K55
