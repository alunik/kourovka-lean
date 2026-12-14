import K20111.Order

/-! Dividing arbitrarily high tails between the two pure monomials. -/

noncomputable section
namespace K20111
open MvPowerSeries

private theorem lift_coeff_zero {n : ℕ} {f : R} (h : O n f) {e : Bool →₀ ℕ}
    (he : e.degree < n) : coeff e f = 0 :=
  coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr he) h)

private theorem lift_quotient_order {n p : ℕ} {f : R} {i : Bool}
    (h : O n (X i ^ p * f)) : O (n-p) f := by
  refine nat_le_order fun e he => ?_
  have he' : (Finsupp.single i p + e).degree < n := by
    rw [map_add, Finsupp.degree_single]
    omega
  have hz := lift_coeff_zero h he'
  rw [X_pow_eq, coeff_add_monomial_mul, one_mul] at hz
  exact hz

/-- This works for the entire error term, so no homogeneous projection is required. -/
theorem lift_split {n p q : ℕ} {f : R} (h : O n f) (hs : p+q ≤ n) :
    ∃ a b : R, O (n-p) a ∧ O (n-q) b ∧ f = X false ^ p * a + X true ^ q * b := by
  let g : R := fun e => if p ≤ e false then coeff e f else 0
  have hg (e : Bool →₀ ℕ) : coeff e g = if p ≤ e false then coeff e f else 0 := rfl
  have hgo : O n g := by
    refine nat_le_order fun e he => ?_
    rw [hg, lift_coeff_zero h he, ite_self]
  have hd : (X false : R) ^ p ∣ g := by
    refine X_pow_dvd_iff.mpr fun e he => ?_
    rw [hg, ite_eq_right (not_le.mpr he)]
  have hd' : (X true : R) ^ q ∣ f-g := by
    refine X_pow_dvd_iff.mpr fun e he => ?_
    rw [map_sub, hg]
    split
    · exact sub_self _
    · have deg : e.degree = e false + e true := by
        rw [Finsupp.degree_eq_sum]
        simp [add_comm]
      rw [lift_coeff_zero h (show e.degree < n by omega), sub_zero]
  obtain ⟨a, ha⟩ := hd
  obtain ⟨b, hb⟩ := hd'
  refine ⟨a, b, lift_quotient_order (i := false) ?_, lift_quotient_order (i := true) ?_, ?_⟩
  · rw [← ha]
    exact hgo
  · rw [← hb]
    exact h.sub hgo
  · rw [← ha, ← hb, add_sub_cancel]

end K20111
