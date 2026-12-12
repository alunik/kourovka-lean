import Caprace.Tower
import Caprace.Penalty
import Mathlib.Data.Nat.Log

/-! # Scalar bounds for the independent tower and the two shortening tests -/

noncomputable section
namespace Caprace.Rates
open Filter Finset

def q (d : ℕ) : ℝ := (d : ℝ) - 1
def θ (d : ℕ) : ℝ := 10 / ((d : ℝ) - 3)
def β (d : ℕ) : ℝ := 2 * θ d
def ρ (d : ℕ) : ℝ := Real.sqrt (β d)
def σ (d : ℕ) : ℝ := 2 * ρ d

def R (d N : ℕ) : ℝ := d * probeCoeff (towerCoeff (θ d) N)
  ((((64*N^2 : ℕ) : ℝ)+1) * (N : ℝ)^2) (q d)⁻¹ (β d)

def F (d N : ℕ) : ℝ := R d N + 2 * N * Real.sqrt (q d)
def G (d N : ℕ) : ℝ := probeCoeff (F d N) N (q d)⁻¹ (ρ d)

/-- Number of halvings needed to reach zero. -/
def depth (n : ℕ) : ℕ := Nat.log 2 (2*n)

/-- A common upper bound for the multipliers in one shortening operation. -/
def factor (d N : ℕ) : ℝ := (1 + G d N) * (1 + (N : ℝ)*d)

def ret (d N j : ℕ) : ℝ := factor d N ^ (2 * depth j)
def hit (d N j : ℕ) : ℝ := factor d N ^ (2 * depth j + 1)
def pref (d N : ℕ) : ℝ := factor d N ^ (2 * depth N + 2)

variable {d N n j : ℕ}

theorem real_ge (hd : 401 ≤ d) : (401 : ℝ) ≤ d := by exact_mod_cast hd

theorem q_ge (hd : 401 ≤ d) : 2 ≤ q d := by unfold q; linarith [real_ge hd]
theorem q_pos (hd : 401 ≤ d) : 0 < q d := by linarith [q_ge hd]
theorem θ_pos (hd : 401 ≤ d) : 0 < θ d := by
  exact div_pos (by norm_num) (by linarith [real_ge hd])

theorem inv_le_θ (hd : 401 ≤ d) : (q d)⁻¹ ≤ θ d := by
  unfold θ
  rw [← one_div, div_le_div_iff₀ (q_pos hd) (by linarith [real_ge hd])]
  unfold q
  linarith [real_ge hd]

theorem inv_θ_le (_hd : 401 ≤ d) : (θ d)⁻¹ ≤ (d : ℝ) := by
  rw [θ, inv_div]
  linarith [Nat.cast_nonneg (α := ℝ) d]

theorem β_pos (hd : 401 ≤ d) : 0 < β d := by unfold β; linarith [θ_pos hd]

theorem inv_lt_β (hd : 401 ≤ d) : (q d)⁻¹ < β d := by
  unfold β; linarith [θ_pos hd, inv_le_θ hd]

theorem β_le_one (hd : 401 ≤ d) : β d ≤ 1 := by
  have hv : 0 < (d : ℝ) - 3 := by linarith [real_ge hd]
  rw [β, θ, ← mul_div_assoc, div_le_iff₀ hv]
  linarith [real_ge hd]

theorem ρ_pos (hd : 401 ≤ d) : 0 < ρ d := Real.sqrt_pos_of_pos (β_pos hd)

theorem β_le_ρ (hd : 401 ≤ d) : β d ≤ ρ d :=
  (Real.le_sqrt (β_pos hd).le (β_pos hd).le).2 (by
    nlinarith [β_le_one hd, β_pos hd])

theorem inv_lt_ρ (hd : 401 ≤ d) : (q d)⁻¹ < ρ d :=
  (inv_lt_β hd).trans_le (β_le_ρ hd)

theorem ρ_lt_σ (hd : 401 ≤ d) : ρ d < σ d := by unfold σ; linarith [ρ_pos hd]

theorem inv_lt_σ (hd : 401 ≤ d) : (q d)⁻¹ < σ d := (inv_lt_ρ hd).trans (ρ_lt_σ hd)

theorem σ_pos (hd : 401 ≤ d) : 0 < σ d := (ρ_pos hd).trans (ρ_lt_σ hd)

theorem R_nonneg (hd : 401 ≤ d) (N : ℕ) : 0 ≤ R d N := by
  have hp := (zero_le_one.trans (towerCoeff_ge_one (θ_pos hd) N))
  have hb := sub_pos.mpr (inv_lt_β hd)
  unfold R probeCoeff
  positivity

theorem F_nonneg (hd : 401 ≤ d) (N : ℕ) : 0 ≤ F d N := by
  have := R_nonneg hd N
  unfold F
  positivity

theorem G_nonneg (hd : 401 ≤ d) (N : ℕ) : 0 ≤ G d N := by
  have hf := F_nonneg hd N
  have hr := sub_pos.mpr (inv_lt_ρ hd)
  unfold G probeCoeff
  positivity

theorem factor_ge_one (hd : 401 ≤ d) (N : ℕ) : 1 ≤ factor d N := by
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (G_nonneg hd _))
    (le_add_of_nonneg_right (by positivity))

theorem factor_pos (hd : 401 ≤ d) (N : ℕ) : 0 < factor d N :=
  zero_lt_one.trans_le (factor_ge_one hd _)

theorem depth_mono {i j : ℕ} (hi : i ≤ j) : depth i ≤ depth j :=
  Nat.log_mono_right (Nat.mul_le_mul_left 2 hi)

theorem depth_half (hj : 0 < j) : depth (j/2) + 1 ≤ depth j := by
  unfold depth
  rw [Nat.mul_comm 2 j, Nat.log_mul_base (by norm_num : 1 < (2:ℕ)) hj.ne']
  exact Nat.succ_le_succ (Nat.log_mono_right (Nat.mul_div_le j 2))

theorem depth_pos (hj : 0 < j) : 0 < depth j :=
  Nat.log_pos (by norm_num) (by omega)

theorem ret_ge_one (hd : 401 ≤ d) (N j : ℕ) : 1 ≤ ret d N j :=
  one_le_pow₀ (factor_ge_one hd N)

theorem hit_ge_one (hd : 401 ≤ d) (N j : ℕ) : 1 ≤ hit d N j :=
  one_le_pow₀ (factor_ge_one hd N)

theorem ret_mono (hd : 401 ≤ d) (N : ℕ) {i j : ℕ} (h : i ≤ j) :
    ret d N i ≤ ret d N j :=
  pow_le_pow_right₀ (factor_ge_one hd N) (Nat.mul_le_mul_left 2 (depth_mono h))

theorem ret_le_hit (hd : 401 ≤ d) (N j : ℕ) : ret d N j ≤ hit d N j :=
  pow_le_pow_right₀ (factor_ge_one hd N) (Nat.le_add_right _ _)

theorem hit_half_le (hd : 401 ≤ d) (N : ℕ) (hj : 0 < j) :
    hit d N (j/2) ≤ ret d N j := by
  apply pow_le_pow_right₀ (factor_ge_one hd N)
  have := depth_half hj
  omega

theorem price {A W δ : ℝ} (hd : 401 ≤ d) (hA : A ≤ 1 + G d N)
    (hw : 1 ≤ W) (hδ : θ d ≤ δ) :
    A * (1 + (N : ℝ) * W / δ) ≤ factor d N * W := by
  have h₁ : 0 < δ := (θ_pos hd).trans_le hδ
  have h₂ : δ⁻¹ ≤ (d : ℝ) :=
    ((inv_le_inv₀ h₁ (θ_pos hd)).mpr hδ).trans (inv_θ_le hd)
  have hw' : 0 ≤ W := zero_le_one.trans hw
  have hg := G_nonneg hd N
  unfold factor
  rw [mul_assoc, div_eq_mul_inv]
  refine mul_le_mul hA ?_ (by positivity) (by positivity)
  calc
    _ ≤ W + N * W * (d : ℝ) := add_le_add hw (mul_le_mul_of_nonneg_left h₂ (by positivity))
    _ = _ := by ring

theorem ret_step (hd : 401 ≤ d) (N : ℕ) (hj : 0 < j) :
    G d N * (1 + N * hit d N (j/2) / (σ d - ρ d)) ≤ ret d N j := by
  have hδ : θ d ≤ σ d - ρ d := by
    have hh := β_le_ρ hd
    unfold β at hh
    unfold σ
    linarith [θ_pos hd]
  refine (price hd (by linarith : G d N ≤ 1 + G d N) (hit_ge_one hd N (j/2)) hδ).trans ?_
  unfold hit ret
  rw [← pow_succ']
  apply pow_le_pow_right₀ (factor_ge_one hd N)
  have := depth_half hj
  omega

theorem θ_le_σ_sub_inv (hd : 401 ≤ d) : θ d ≤ σ d - (q d)⁻¹ := by
  have hh := β_le_ρ hd
  unfold β at hh
  unfold σ
  linarith [inv_le_θ hd, θ_pos hd]

theorem hit_step (hd : 401 ≤ d) (N j : ℕ) :
    1 + N * ret d N j / (σ d - (q d)⁻¹) ≤ hit d N j := by
  have hh := price hd (le_add_of_nonneg_right (G_nonneg hd N))
    (ret_ge_one hd N j) (θ_le_σ_sub_inv hd)
  rw [one_mul] at hh
  simpa only [hit, ret, pow_succ'] using hh

theorem pref_step (hd : 401 ≤ d) (N : ℕ) :
    1 + N * hit d N N / (σ d - (q d)⁻¹) ≤ pref d N := by
  have hh := price hd (le_add_of_nonneg_right (G_nonneg hd N))
    (hit_ge_one hd N N) (θ_le_σ_sub_inv hd)
  rw [one_mul] at hh
  unfold pref
  rw [show 2*depth N + 2 = 2*depth N + 1 + 1 by rfl, pow_succ']
  exact hh

theorem pref_pos (hd : 401 ≤ d) (N : ℕ) : 0 < pref d N :=
  pow_pos (factor_pos hd N) _

end Caprace.Rates

