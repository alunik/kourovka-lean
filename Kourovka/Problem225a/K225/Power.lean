import Mathlib

/-! A real character obtained by comparing powers in a bi-ordered group. -/

namespace K225

variable {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]

omit [MulRightMono G] in
private theorem strict_zpowers {t : G} (ht : 1 < t) :
    StrictMono (fun k : ℤ => t ^ k) := by
  apply strictMono_int_of_lt_succ
  intro k
  rw [zpow_add_one]
  simpa only [mul_one] using mul_lt_mul_right ht (t ^ k)

private theorem power_floor {t z : G} (ht : 1 < t)
    (hz : ∃ n : ℕ, z ≤ t ^ n ∧ z⁻¹ ≤ t ^ n) :
    ∃ k : ℤ, t ^ k ≤ z ∧ z < t ^ (k + 1) := by
  obtain ⟨n, hu, hl⟩ := hz
  have upper : z ≤ t ^ (n : ℤ) := by simpa only [zpow_natCast] using hu
  have lower : t ^ (-(n : ℤ)) ≤ z := by
    rw [zpow_neg, zpow_natCast]
    simpa only [inv_inv] using inv_le_inv_iff.mpr hl
  obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd (P := fun l => t ^ l ≤ z)
    ⟨(n : ℤ), fun l h => (strict_zpowers ht).le_iff_le.mp (h.trans upper)⟩
    ⟨-(n : ℤ), lower⟩
  refine ⟨k, hk, lt_of_not_ge fun h => ?_⟩
  exact (lt_add_one k).not_ge (hmax (k + 1) h)

/-- Lower rational estimates on the value at x, using positive denominators. -/
private def power_cut (t x : G) : Set ℝ :=
  {r | ∃ (n : ℕ) (k : ℤ), 0 < n ∧ t ^ k ≤ x ^ n ∧ r = (k : ℝ) / n}

/-- Compare at the common exponent mn. -/
private theorem power_upper {t x : G} (ht : 1 < t) {n : ℕ} (hn : 0 < n)
    {b : ℤ} (hb : x ^ n < t ^ b) :
    ∀ r ∈ power_cut t x, r ≤ (b : ℝ) / n := by
  rintro _ ⟨m, a, hm, ha, rfl⟩
  have cmp : t ^ (a * (n : ℤ)) < t ^ (b * (m : ℤ)) := by
    rw [zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    calc
      (t ^ a) ^ n ≤ (x ^ m) ^ n := pow_le_pow_left' ha n
      _ = (x ^ n) ^ m := (pow_mul x m n).symm.trans (pow_mul' x m n)
      _ < (t ^ b) ^ m := pow_lt_pow_left' hm.ne' hb
  have h : a * (n : ℤ) ≤ b * (m : ℤ) := ((strict_zpowers ht).lt_iff_lt.mp cmp).le
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)).mpr
  exact_mod_cast h

private theorem power_interval {t x : G} (ht : 1 < t) {n : ℕ} (hn : 0 < n)
    {a b : ℤ} (ha : t ^ a ≤ x ^ n) (hb : x ^ n < t ^ b) :
    (a : ℝ) ≤ sSup (power_cut t x) * n ∧ sSup (power_cut t x) * n ≤ (b : ℝ) := by
  have lo : (a : ℝ) / n ∈ power_cut t x := ⟨n, a, hn, ha, rfl⟩
  have hi := power_upper ht hn hb
  exact ⟨(div_le_iff₀ (Nat.cast_pos.mpr hn)).mp (le_csSup ⟨_, hi⟩ lo),
    (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp (csSup_le ⟨_, lo⟩ hi)⟩

/-- The two cyclic permutations of an alternating word lie between the
two sorted words. Stripping off the first and last letters swaps permutations. -/
private theorem ordered_products {x y : G} (h : x * y ≤ y * x) (n : ℕ) :
    x ^ n * y ^ n ≤ (x * y) ^ n ∧ (y * x) ^ n ≤ y ^ n * x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have swap := pow_le_pow_left' h n
    constructor
    · calc
        x ^ (n + 1) * y ^ (n + 1) = x * (x ^ n * y ^ n) * y := by
          rw [pow_succ' x, pow_succ y]
          simp only [mul_assoc]
        _ ≤ x * (y * x) ^ n * y := mul_le_mul_left (mul_le_mul_right (ih.1.trans swap) x) y
        _ = (x * y) ^ (n + 1) := by rw [← mul_pow_mul, pow_succ, mul_assoc]
    · calc
        (y * x) ^ (n + 1) = y * (x * y) ^ n * x := by rw [← mul_pow_mul, pow_succ, mul_assoc]
        _ ≤ y * (y ^ n * x ^ n) * x := mul_le_mul_left (mul_le_mul_right (swap.trans ih.2) y) x
        _ = y ^ (n + 1) * x ^ (n + 1) := by
          rw [pow_succ' y, pow_succ x]
          simp only [mul_assoc]

private theorem product_floor_bounds {t x y : G} {n : ℕ} {a b : ℤ}
    (hx : t ^ a ≤ x ^ n) (hx' : x ^ n < t ^ (a + 1))
    (hy : t ^ b ≤ y ^ n) (hy' : y ^ n < t ^ (b + 1)) :
    t ^ (a + b) ≤ (x * y) ^ n ∧ (x * y) ^ n < t ^ (a + b + 2) := by
  rcases le_total (x * y) (y * x) with h | h
  · obtain ⟨l, u⟩ := ordered_products h n
    constructor
    · rw [zpow_add]
      exact (mul_le_mul' hx hy).trans l
    · rw [show a + b + 2 = (b + 1) + (a + 1) by omega, zpow_add]
      exact ((pow_le_pow_left' h n).trans u).trans_lt (mul_lt_mul_of_lt_of_lt hy' hx')
  · obtain ⟨l, u⟩ := ordered_products h n
    constructor
    · rw [add_comm a b, zpow_add]
      exact (mul_le_mul' hy hx).trans (l.trans (pow_le_pow_left' h n))
    · rw [show a + b + 2 = (a + 1) + (b + 1) by omega, zpow_add]
      exact u.trans_lt (mul_lt_mul_of_lt_of_lt hx' hy')

private theorem le_of_scaled_error {u v : ℝ}
    (h : ∀ n : ℕ, 0 < n → u * n ≤ v * n + 2) : u ≤ v := by
  by_contra! hv
  obtain ⟨n, hn⟩ := exists_lt_nsmul (sub_pos.mpr hv) (2 : ℝ)
  rw [nsmul_eq_mul] at hn
  have hpos : 0 < n := Nat.pos_of_ne_zero (by
    intro he
    norm_num [he] at hn)
  linarith only [h n hpos, hn]

/-- On a subgroup bounded by the powers of t, the positive values of a
real character detect precisely those elements whose powers reach t. -/
theorem power_character (H : Subgroup G) (t : G) (ht : 1 < t)
    (hb : ∀ x ∈ H, ∃ n : ℕ, x ≤ t^n ∧ x⁻¹ ≤ t^n) :
    ∃ f : G → ℝ, (∀ x ∈ H, ∀ y ∈ H, f (x*y) = f x + f y) ∧
      (∀ x ∈ H, 0 < f x ↔ ∃ n : ℕ, t ≤ x^n) := by
  -- Comparing powers only requires t in the ambient group.
  refine ⟨fun x => sSup (power_cut t x), ?_, ?_⟩
  · intro x hx y hy
    have error (n : ℕ) (hn : 0 < n) :
        sSup (power_cut t (x * y)) * n ≤ (sSup (power_cut t x) + sSup (power_cut t y)) * n + 2 ∧
        (sSup (power_cut t x) + sSup (power_cut t y)) * n ≤ sSup (power_cut t (x * y)) * n + 2 := by
      obtain ⟨a, ha, ha'⟩ := power_floor ht (hb _ (H.pow_mem hx n))
      obtain ⟨b, hb₁, hb₂⟩ := power_floor ht (hb _ (H.pow_mem hy n))
      obtain ⟨p, q⟩ := product_floor_bounds ha ha' hb₁ hb₂
      have h₁ := power_interval ht hn ha ha'
      have h₂ := power_interval ht hn hb₁ hb₂
      have h₃ := power_interval ht hn p q
      push_cast at h₁ h₂ h₃
      constructor <;> linarith only [h₁, h₂, h₃]
    exact le_antisymm (le_of_scaled_error fun n hn => (error n hn).1)
      (le_of_scaled_error fun n hn => (error n hn).2)
  · intro x hx
    obtain ⟨a, ha, ha'⟩ := power_floor ht (hb x hx)
    have hlow : (a : ℝ) / (1 : ℕ) ∈ power_cut t x := ⟨1, a, Nat.one_pos, by simpa, rfl⟩
    have hhigh : BddAbove (power_cut t x) :=
      ⟨_, power_upper ht Nat.one_pos (by simpa using ha' : x ^ (1 : ℕ) < t ^ (a + 1))⟩
    rw [lt_csSup_iff hhigh ⟨_, hlow⟩]
    constructor
    · rintro ⟨_, ⟨n, k, hn, hk, rfl⟩, hp⟩
      have hkr : 0 < (k : ℝ) := (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hn)).mp hp
      have hkz : (0 : ℤ) < k := by exact_mod_cast hkr
      have he : t ^ (1 : ℤ) ≤ t ^ k := (strict_zpowers ht).monotone (by omega)
      exact ⟨n, (by simpa only [zpow_one] using he : t ≤ t ^ k).trans hk⟩
    · rintro ⟨n, hn⟩
      have hnpos : 0 < n := Nat.pos_of_ne_zero (by
        intro he
        rw [he, pow_zero] at hn
        exact ht.not_ge hn)
      exact ⟨_, ⟨n, 1, hnpos, by simpa only [zpow_one] using hn, rfl⟩, by positivity⟩

end K225
