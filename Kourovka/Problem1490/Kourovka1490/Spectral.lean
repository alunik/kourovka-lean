import Mathlib

/-!
# The spectral obstruction for the two right derivations

A nonempty finite set of nontrivial complementary frequencies cannot satisfy the
cancellation condition coming from the three cyclic summands of Jacobi.
-/

namespace Kourovka1490.Spectral

/-- A tuple of three frequencies can occur in a specified cyclic position only
if the outer singleton and the two normalized inner frequencies occur. -/
def Matches (S : Finset ℂ) (a b c : ℂ) : Prop :=
  a ∈ S ∧ b + c ≠ 0 ∧ b / (b + c) ∈ S ∧ c / (b + c) ∈ S

/-- Necessary cancellation in one of the two other cyclic positions. -/
def Cancellation (S : Finset ℂ) : Prop :=
  ∀ a ∈ S, ∀ g ∈ S,
    Matches S (a * g) ((1 - a) * g) (1 - g) ∨
    Matches S ((1 - a) * g) (a * g) (1 - g)

private lemma complementary_norm_identity (a : ℂ) :
    ‖1 - a * (1 - a)‖ ^ 2 - ‖a‖ ^ 2 =
    (‖a‖ ^ 2 - 1) ^ 2 - ‖1 - a‖ ^ 2 * (1 + ‖a‖ ^ 2 - ‖1 - a‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im]
  ring

private lemma plus_norm_identity (a : ℂ) :
    ‖1 + a‖ ^ 2 + ‖1 - a‖ ^ 2 = 2 + 2 * ‖a‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
  ring

private lemma real_bound {x y : ℝ} (hx : 1 ≤ x) (hy : 0 < y) (hy' : y ≤ 1)
    (hxy : x ≤ 1 + y) : (x - 1) ^ 2 - y * (1 + x - y) < 0 := by
  have h := mul_le_mul_of_nonneg_right (show x - 1 ≤ y by linarith) (sub_nonneg.mpr hx)
  nlinarith [mul_le_mul_of_nonneg_left hy' hy.le]

/-- The denominator of the possible second match is too small. -/
theorem complementary_norm_lt {a : ℂ} {k : ℕ} (hk : 2 ≤ k)
    (ha : a ^ k + (1 - a) ^ k = 1) (hr : 1 ≤ ‖a‖)
    (hs : ‖1 - a‖ ≤ 1) (hn : 1 - a ≠ 0) :
    ‖a ^ 2 + (1 - a)‖ < ‖a‖ := by
  have hpow : ‖a‖ ^ 2 ≤ 1 + ‖1 - a‖ ^ 2 := by
    calc
      ‖a‖ ^ 2 ≤ ‖a‖ ^ k := pow_le_pow_right₀ hr hk
      _ = ‖1 - (1 - a) ^ k‖ := by rw [← norm_pow, ← eq_sub_of_add_eq ha]
      _ ≤ ‖(1 : ℂ)‖ + ‖(1 - a) ^ k‖ := norm_sub_le _ _
      _ ≤ 1 + ‖1 - a‖ ^ 2 := by
        rw [norm_one, norm_pow]
        exact add_le_add le_rfl (pow_le_pow_of_le_one (norm_nonneg _) hs hk)
  have hb : ‖1 - a * (1 - a)‖ ^ 2 - ‖a‖ ^ 2 < 0 := by
    rw [complementary_norm_identity]
    exact real_bound (by nlinarith) (pow_pos (norm_pos_iff.mpr hn) _)
      (by nlinarith [norm_nonneg (1 - a)]) hpow
  rw [show a ^ 2 + (1 - a) = 1 - a * (1 - a) by ring]
  by_contra! h
  nlinarith [norm_nonneg a]

private lemma noSmallPair {S : Finset ℂ} (hS : S.Nonempty)
    (hne : ∀ a ∈ S, a ≠ 0) (hc : Cancellation S)
    (a : ℂ) (ha : a ∈ S) (hl : ‖a‖ < 1) (hr : ‖1 - a‖ < 1) : False := by
  obtain ⟨g, hg, hmin⟩ := S.exists_min_image (fun z => ‖z‖) hS
  have hp := norm_pos_iff.mpr (hne g hg)
  have fail (b : ℂ) (hb : ‖b‖ < 1) (hbg : b * g ∈ S) : False := by
    have h : ‖g‖ ≤ ‖b * g‖ := hmin _ hbg
    rw [norm_mul] at h
    nlinarith
  rcases hc a ha g hg with h | h
  · exact fail a hl h.1
  · exact fail (1 - a) hr h.1

theorem frequency_contradiction {S : Finset ℂ} {k : ℕ} (hk : 2 ≤ k)
    (hS : S.Nonempty) (hne : ∀ a ∈ S, a ≠ 0)
    (hsym : ∀ a ∈ S, 1 - a ∈ S)
    (hpow : ∀ a ∈ S, a ^ k + (1 - a) ^ k = 1)
    (hc : Cancellation S) : False := by
  obtain ⟨a, ha, hmax⟩ := S.exists_max_image (fun z => ‖z‖) hS
  have hp : 0 < ‖a‖ := norm_pos_iff.mpr (hne _ ha)
  have hn := hne _ (hsym _ ha)
  have hba : ‖1 - a‖ ≤ ‖a‖ := hmax _ (hsym _ ha)
  have hr : 1 ≤ ‖a‖ := by
    by_contra! h
    exact noSmallPair hS hne hc a ha h (lt_of_le_of_lt hba h)
  rcases hc a ha a ha with ⟨h1, hx, _, h3⟩ | ⟨h1, hx, h2, _⟩
  · have h : ‖a * a‖ ≤ ‖a‖ := hmax _ h1
    rw [norm_mul] at h
    have hr1 : ‖a‖ = 1 := by nlinarith
    have hsum : 1 < ‖1 + a‖ := by
      by_contra! hle
      nlinarith [plus_norm_identity a, norm_nonneg (1 - a), norm_nonneg (1 + a)]
    have hdiv : ‖(1 - a) / ((1 - a) * a + (1 - a))‖ < 1 := by
      rw [norm_div, show (1 - a) * a + (1 - a) = (1 - a) * (1 + a) by ring, norm_mul]
      have hpos := norm_pos_iff.mpr hn
      exact (div_lt_one (by positivity)).mpr (by nlinarith)
    have hcomp : 1 - (1 - a) / ((1 - a) * a + (1 - a)) =
        a * ((1 - a) / ((1 - a) * a + (1 - a))) := by
      rw [← mul_div_assoc, sub_eq_iff_eq_add, ← add_div, eq_div_iff hx]
      ring
    apply noSmallPair hS hne hc _ h3 hdiv
    rw [hcomp, norm_mul, hr1, one_mul]
    exact hdiv
  · have h : ‖(1 - a) * a‖ ≤ ‖a‖ := hmax _ h1
    rw [norm_mul] at h
    have hs : ‖1 - a‖ ≤ 1 := by nlinarith
    have hstrict := complementary_norm_lt hk (hpow _ ha) hr hs hn
    have hle : ‖a * a / (a * a + (1 - a))‖ ≤ ‖a‖ := hmax _ h2
    rw [norm_div, norm_mul, div_le_iff₀ (norm_pos_iff.mpr hx)] at hle
    rw [sq] at hstrict
    exact (not_lt_of_ge hle) (mul_lt_mul_of_pos_left hstrict hp)

end Kourovka1490.Spectral
