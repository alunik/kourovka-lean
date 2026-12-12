import K2148.Quasi

/-!
# Homogenization of a real quasimorphism

Compare the estimates for the same power written both as `(x ^ m) ^ n` and
as `(x ^ n) ^ m`. This places every lower normalized estimate below every
upper estimate. The supremum of the lower estimates is the required value.
-/

namespace K2148

variable {G : Type} [Group G]

/-- A unique real slope is determined by bounded errors in all multiples. -/
theorem eq_of_nat_mul_bound {a b B : ℝ}
    (h : ∀ n : ℕ, |(n : ℝ) * (a - b)| ≤ B) : a = b := by
  by_contra hab
  have hp := abs_pos.mpr (sub_ne_zero.mpr hab)
  obtain ⟨n, hn⟩ := exists_nat_gt (B / |a - b|)
  have hle := h n
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hle
  exact ((div_lt_iff₀ hp).mp hn).not_ge hle

private theorem power_error {f : G → ℝ} {C : ℝ}
    (hf : ∀ x y, |f (x * y) - f x - f y| ≤ C) (x : G) (n : ℕ) (hn : 0 < n) :
    |f (x ^ n) - (n : ℝ) * f x| ≤ (n : ℝ) * C := by
  have hC := (abs_nonneg _).trans (hf 1 1)
  induction n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ n ih =>
    cases n with
    | zero => simpa using hC
    | succ n =>
      have hi := abs_le.mp (ih (Nat.succ_pos _))
      have hm := abs_le.mp (hf (x ^ (n + 1)) x)
      rw [pow_succ, Nat.cast_succ]
      exact abs_le.mpr ⟨by linarith only [hi.1, hm.1], by linarith only [hi.2, hm.2]⟩

private theorem common_slope {f : G → ℝ} {C : ℝ}
    (hf : ∀ x y, |f (x * y) - f x - f y| ≤ C) (x : G) :
    ∃ a : ℝ, ∀ n : ℕ, |(n : ℝ) * a - f (x ^ n)| ≤ C := by
  let S := {t : ℝ | ∃ m : ℕ, 0 < m ∧ (f (x ^ m) - C) / (m : ℝ) = t}
  refine ⟨sSup S, ?_⟩
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hf 1 1
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hub : ∀ t ∈ S, t ≤ (f (x ^ n) + C) / (n : ℝ) := by
    rintro t ⟨m, hm, rfl⟩
    apply (div_le_div_iff₀ (Nat.cast_pos.mpr hm) hn').mpr
    have left := (abs_le.mp (power_error hf (x ^ m) n hn)).1
    have right := (abs_le.mp (power_error hf (x ^ n) m hm)).2
    rw [← pow_mul, Nat.mul_comm m n, pow_mul] at left
    linarith only [left, right]
  have hmem : (f (x ^ n) - C) / (n : ℝ) ∈ S := ⟨n, hn, rfl⟩
  have hlo := (div_le_iff₀ hn').mp (le_csSup ⟨_, hub⟩ hmem)
  have hhi := (le_div_iff₀ hn').mp (csSup_le ⟨_, hmem⟩ hub)
  exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- Homogenizing a real quasimorphism loses at most a factor four in the defect.
The error estimate also fixes its value on any exactly linear sequence of powers. -/
theorem homogenize {f : G → ℝ} {C : ℝ}
    (hf : ∀ x y, |f (x * y) - f x - f y| ≤ C) :
    ∃ q : G → ℝ, HQ q (4 * C) ∧ ∀ x (n : ℕ), |(n : ℝ) * q x - f (x ^ n)| ≤ C := by
  choose q hq using common_slope hf
  have hone : |f 1| ≤ C := by simpa using hf 1 1
  have hC := (abs_nonneg _).trans hone
  have hnear (x : G) : |q x - f x| ≤ C := by simpa using hq x 1
  have hpow (x : G) (m : ℕ) : q (x ^ m) = (m : ℝ) * q x := by
    apply eq_of_nat_mul_bound (B := 2 * C)
    intro n
    have h1 := abs_le.mp (hq (x ^ m) n)
    have h2 := abs_le.mp (hq x (m * n))
    rw [pow_mul, Nat.cast_mul] at h2
    exact abs_le.mpr ⟨by linarith only [h1.1, h2.2], by linarith only [h1.2, h2.1]⟩
  have hinv (x : G) : q x⁻¹ = -q x := by
    apply eq_of_nat_mul_bound (B := 4 * C)
    intro n
    have h1 := abs_le.mp (hq x⁻¹ n)
    have h2 := abs_le.mp (hq x n)
    have h3 := abs_le.mp (hf (x ^ n)⁻¹ (x ^ n))
    have h4 := abs_le.mp hone
    rw [inv_pow] at h1
    rw [inv_mul_cancel] at h3
    exact abs_le.mpr
      ⟨by linarith only [h1.1, h2.1, h3.2, h4.1],
       by linarith only [h1.2, h2.2, h3.1, h4.2]⟩
  refine ⟨q, ⟨by linarith only [hC], ?_, ?_⟩, hq⟩
  · intro x y
    have hx := abs_le.mp (hnear x)
    have hy := abs_le.mp (hnear y)
    have hp := abs_le.mp (hnear (x * y))
    have hd := abs_le.mp (hf x y)
    exact abs_le.mpr
      ⟨by linarith only [hx.2, hy.2, hp.1, hd.1],
       by linarith only [hx.1, hy.1, hp.2, hd.2]⟩
  · intro x j
    cases j with
    | ofNat n => simpa using hpow x n
    | negSucc n =>
      simp [zpow_negSucc, hinv, hpow]
      linarith only

end K2148
