import Caprace.Rates

/-! # Polynomial factors and logarithmic growth of the trajectory prefactor -/

noncomputable section
namespace Caprace.Rates
open Filter

variable {d n N : ℕ}

/-- The tower recursion makes at most one multiplication per halving. -/
theorem towerCoeff_pow {x : ℝ} (hd : 401 ≤ d) (hdx : (d : ℝ) ≤ x)
    (hnx : (n : ℝ) ≤ x) : towerCoeff (θ d) n ≤ x ^ (4 * depth n) := by
  have hx : 2 ≤ x := by linarith [real_ge hd]
  have hx₀ : 0 ≤ x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have ht := θ_pos hd
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [towerCoeff]
    split
    · exact one_le_pow₀ hx₁
    · rename_i hn
      have hstep := depth_half (Nat.pos_of_ne_zero hn)
      have hh : ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n 2
      have hprev := ih (n/2) (by omega) (hh.trans hnx)
      have hpos := zero_le_one.trans (towerCoeff_ge_one ht (n/2))
      have hinv := (inv_θ_le hd).trans hdx
      have hp : 1 ≤ x^3 * x^(4 * depth (n/2)) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx₁) (one_le_pow₀ hx₁)
      rw [div_eq_mul_inv]
      calc
        _ ≤ 1 + x^2 * x^(4 * depth (n/2)) * x := by gcongr
        _ = 1 + x^3 * x^(4 * depth (n/2)) := by ring
        _ ≤ 2 * (x^3 * x^(4 * depth (n/2))) := by linarith
        _ ≤ x * (x^3 * x^(4 * depth (n/2))) :=
          mul_le_mul_of_nonneg_right hx (zero_le_one.trans hp)
        _ = x^(4 * (depth (n/2) + 1)) := by rw [Nat.mul_add, pow_add]; ring
        _ ≤ _ := pow_le_pow_right₀ hx₁ (Nat.mul_le_mul_left 4 hstep)

private theorem add_step {x a b : ℝ} {m : ℕ} (hx : 2 ≤ x)
    (ha : a ≤ x^m) (hb : b ≤ x^m) : a + b ≤ x^(m+1) := by
  have hx' : 0 ≤ x := by linarith
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_left hx (pow_nonneg hx' m)]

private theorem plus_one_step {x a : ℝ} {m : ℕ} (hx : 2 ≤ x) (ha : a ≤ x^m) :
    1+a ≤ x^(m+1) := add_step hx (one_le_pow₀ (by linarith)) ha

private theorem div_step {x a δ : ℝ} {m : ℕ} (hd : 401 ≤ d) (hx : (d : ℝ) ≤ x)
    (ha : a ≤ x^m) (hδ : θ d ≤ δ) : a / δ ≤ x^(m+1) := by
  have hh : 0 < δ := (θ_pos hd).trans_le hδ
  have hi : δ⁻¹ ≤ x :=
    ((inv_le_inv₀ hh (θ_pos hd)).mpr hδ).trans ((inv_θ_le hd).trans hx)
  have hx₀ : 0 ≤ x := (Nat.cast_nonneg d).trans hx
  rw [div_eq_mul_inv, pow_succ]
  exact mul_le_mul ha hi (by positivity) (by positivity)

/-- A single base raised to a logarithmic power dominates all factors prior
to the return and target recursions, including the 64N²-probe coefficient. -/
theorem factor_le (hd : 401 ≤ d) (hn : 0 < N) :
    factor d N ≤ ((2 * (d : ℝ) * N)^depth N)^20 := by
  let y := 2 * (d : ℝ) * N
  let x := y^depth N
  have hnr : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hdr := real_ge hd
  have hdy : (d : ℝ) ≤ y := by unfold y; nlinarith
  have hny : (N : ℝ) ≤ y := by unfold y; nlinarith
  have hyx : y ≤ x := by
    simpa [x] using pow_le_pow_right₀ (by linarith : 1 ≤ y)
      (show 1 ≤ depth N from depth_pos hn)
  have hdx := hdy.trans hyx
  have hnx := hny.trans hyx
  have hx : 2 ≤ x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ : 0 ≤ x := by linarith
  have hA : towerCoeff (θ d) N ≤ x^4 := by
    unfold x
    rw [← pow_mul, Nat.mul_comm]
    exact towerCoeff_pow hd hdy hny
  have hC : (((64*N^2 : ℕ) : ℝ)+1) * (N : ℝ)^2 ≤ x^5 := by
    push_cast
    calc
      _ ≤ 65 * (N : ℝ)^2 * N^2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ ≤ x * x^2 * x^2 := by gcongr; linarith
      _ = _ := by ring
  have hδ : θ d ≤ β d - (q d)⁻¹ := by unfold β; linarith [inv_le_θ hd]
  have hcost := plus_one_step hx (div_step hd hdx hC hδ)
  have hθ := θ_pos hd
  have hA₀ := zero_le_one.trans (towerCoeff_ge_one hθ N)
  have hδ₀ := sub_pos.mpr (inv_lt_β hd)
  have hR : R d N ≤ x^12 := by
    unfold R probeCoeff
    calc
      _ ≤ x * (x^4 * x^7) := by
        exact mul_le_mul hdx (mul_le_mul hA hcost (by positivity) (by positivity))
          (by positivity) hx₀
      _ = _ := by ring
  have hq : Real.sqrt (q d) ≤ x := by
    rw [Real.sqrt_le_iff]
    unfold q
    exact ⟨hx₀, by nlinarith⟩
  have hs : 2 * (N : ℝ) * Real.sqrt (q d) ≤ x^12 := by
    calc
      _ ≤ x * x * x := by gcongr
      _ = x^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ hx₁ (by norm_num)
  have hF : F d N ≤ x^13 := add_step hx hR hs
  have hδ' : θ d ≤ ρ d - (q d)⁻¹ := by linarith [β_le_ρ hd]
  have hcost' := plus_one_step hx (div_step hd hdx (m := 1)
    (show (N : ℝ) ≤ x^1 by simpa) hδ')
  have hδ₁ := sub_pos.mpr (inv_lt_ρ hd)
  have hG : G d N ≤ x^16 := by
    unfold G probeCoeff
    calc
      _ ≤ x^13 * x^3 := mul_le_mul hF hcost' (by positivity) (by positivity)
      _ = _ := by ring
  have hnd : (N : ℝ)*d ≤ x^2 := by rw [sq]; gcongr
  unfold factor
  change _ ≤ x^20
  calc
    _ ≤ x^17 * x^3 := mul_le_mul (plus_one_step hx hG) (plus_one_step hx hnd)
      (by positivity) (by positivity)
    _ = _ := by ring

theorem depth_log (hn : 0 < N) :
    (depth N : ℝ) * Real.log 2 ≤ Real.log (2 * N) := by
  have hp : (2 : ℝ)^depth N ≤ 2 * N := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : 2*N ≠ 0)
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) hp

def growthConstant : ℝ := 160 / Real.log 2 ^ 3

theorem growthConstant_pos : 0 < growthConstant :=
  div_pos (by norm_num) (pow_pos (Real.log_pos (by norm_num)) _)

/-- Logarithmic growth of the prefactor. The coefficient does not depend
on the size of the tree or on the valence. -/
theorem log_pref_le (hd : 401 ≤ d) (hn : 0 < N) :
    Real.log (pref d N) ≤ seedCap growthConstant d N := by
  have hnr : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hdr := real_ge hd
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hs : Real.log 2 ≤ Real.log (2 * N) := Real.log_le_log (by norm_num) (by linarith)
  have ht : Real.log 2 ≤ Real.log (2 * d) := Real.log_le_log (by norm_num) (by linarith)
  have hj : 1 ≤ 2 * (d : ℝ) * N := by nlinarith
  have hlog := Real.log_nonneg hj
  have hdep : (depth N : ℝ) ≤ Real.log (2*N) / Real.log 2 :=
    (le_div_iff₀ hp).2 (depth_log hn)
  have hk : (2:ℝ) * depth N + 2 ≤ 4 * (Real.log (2*N) / Real.log 2) := by
    have : 1 ≤ Real.log (2*N) / Real.log 2 := (le_div_iff₀ hp).2 (by simpa using hs)
    linarith
  have hy : Real.log (2 * (d : ℝ) * N) ≤
      2 * Real.log (2*d) * Real.log (2*N) / Real.log 2 := by
    have hs' := hp.le.trans hs
    have ht' := hp.le.trans ht
    have hsum : Real.log (2 * (d : ℝ) * N) ≤ Real.log (2*d) + Real.log (2*N) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      apply Real.log_le_log (by linarith)
      nlinarith
    apply hsum.trans
    rw [le_div_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left hs ht', mul_le_mul_of_nonneg_left ht hs']
  let Y := 2 * (d : ℝ) * N
  have hpow : pref d N ≤ ((Y^depth N)^20)^(2 * depth N + 2) :=
    pow_le_pow_left₀ (factor_pos hd N).le (factor_le hd hn) _
  calc
    _ ≤ Real.log (((Y^depth N)^20)^(2 * depth N + 2)) :=
      Real.log_le_log (pref_pos hd N) hpow
    _ = (2 * (depth N : ℝ) + 2) * (20 * ((depth N : ℝ) * Real.log Y)) := by
      rw [Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast
      ring
    _ ≤ (4 * (Real.log (2*N) / Real.log 2)) *
        (20 * ((Real.log (2*N) / Real.log 2) *
          (2 * Real.log (2*d) * Real.log (2*N) / Real.log 2))) := by
      have hs' := hp.le.trans hs
      have ht' := hp.le.trans ht
      unfold Y
      gcongr
    _ = _ := by unfold seedCap growthConstant; ring

theorem pref_le_exp (hd : 401 ≤ d) (hn : 0 < N) :
    pref d N ≤ Real.exp (seedCap growthConstant d N) := by
  calc
    _ = Real.exp (Real.log (pref d N)) := (Real.exp_log (pref_pos hd N)).symm
    _ ≤ _ := Real.exp_le_exp.mpr (log_pref_le hd hn)

end Caprace.Rates
