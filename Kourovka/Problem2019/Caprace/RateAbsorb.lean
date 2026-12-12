import Caprace.RateGrowth

/-!
# From a prescribed sign string to the seed bound

For large valence the gain in the transfer rate pays for both the union
over sign strings and the dependence of the prefactor on the chain length.
-/

noncomputable section
namespace Caprace.Rates
open Filter Finset

private theorem log_cube_absorb (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ B h : ℕ, 0 < B →
      c * Real.log (2 * ((B : ℝ)+h))^3 ≤ C * Real.log (2*B)^3 + h/4 := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    ((Real.isLittleO_pow_log_id_atTop (n := 3)).def
      (show 0 < 1 / (16*c) by positivity))
  let Y := max 2 X
  have hY : 2 ≤ Y := le_max_left _ _
  have hY' : X ≤ Y := le_max_right _ _
  have hy : 0 < Y := by linarith
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hly := Real.log_nonneg (show 1 ≤ Y by linarith)
  let K := 1 + Real.log Y / Real.log 2
  have hk : 0 < K := by unfold K; positivity
  refine ⟨c * K^3, by positivity, ?_⟩
  intro B h hb
  have hb' : (1 : ℝ) ≤ B := by exact_mod_cast hb
  have hh : (0:ℝ) ≤ h := Nat.cast_nonneg h
  have hs : Real.log 2 ≤ Real.log (2*B) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hb₀ := hp.le.trans hs
  have h0 : 0 ≤ Real.log (2*((B:ℝ)+h)) := Real.log_nonneg (by linarith)
  by_cases hsmall : 2*((B:ℝ)+h) ≤ Y * (2*B)
  · have hlog := Real.log_le_log (by positivity) hsmall
    rw [Real.log_mul hy.ne' (by positivity)] at hlog
    have hratio : 1 ≤ Real.log (2*B) / Real.log 2 :=
      (le_div_iff₀ hp).2 (by simpa using hs)
    have hK : Real.log (2*((B:ℝ)+h)) ≤ K * Real.log (2*B) := by
      unfold K
      calc
        _ ≤ Real.log Y * (Real.log (2*B) / Real.log 2) + Real.log (2*B) :=
          hlog.trans (add_le_add (le_mul_of_one_le_right hly hratio) le_rfl)
        _ = _ := by ring
    calc
      _ ≤ c * (K * Real.log (2*B))^3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hK _) hc.le
      _ = c * K^3 * Real.log (2*B)^3 := by ring
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hx : X ≤ 2*((B:ℝ)+h) := by nlinarith
    have hlarge : 2*((B:ℝ)+h) ≤ 4*h := by nlinarith
    have he := hX _ hx
    simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 3),
      abs_of_nonneg (show 0 ≤ 2*((B:ℝ)+h) by positivity)] at he
    have hm : Real.log (2*((B:ℝ)+h))^3 * (16*c) ≤ 2*((B:ℝ)+h) := by
      apply (le_div_iff₀ (by positivity : 0 < 16*c)).mp
      simpa [div_eq_mul_inv, mul_comm] using he
    have hn : 0 ≤ c*K^3 * Real.log (2*B)^3 := by positivity
    linarith

theorem cap_absorb :
    ∃ C : ℝ, 0 < C ∧ ∀ d B h : ℕ, 401 ≤ d → 0 < B →
      seedCap growthConstant d (B+h) ≤
        seedCap C d B + h * (Real.log (2*d) / 4) := by
  obtain ⟨C, hc, h⟩ := log_cube_absorb growthConstant growthConstant_pos
  refine ⟨C, hc, ?_⟩
  intro d B k hd hb
  have hp : 0 ≤ Real.log (2*d) := Real.log_nonneg (by linarith [real_ge hd])
  unfold seedCap
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (h B k hb) hp]

/-- The preassigned rate can be any positive constant. -/
theorem eventually_rate (γ : ℝ) (hγ : 0 < γ) :
    ∀ᶠ d : ℕ in atTop, 2 * σ d * Real.exp (Real.log (2*d) / 4) ≤ γ := by
  obtain ⟨D, hD⟩ := exists_nat_gt (819200 / γ^4)
  filter_upwards [eventually_ge_atTop D, eventually_ge_atTop 401] with d hdd hd
  have hdd' : (D:ℝ) ≤ d := by exact_mod_cast hdd
  have hdr := real_ge hd
  have hden : 0 < (d:ℝ) - 3 := by linarith
  have hg : 819200 ≤ (d:ℝ) * γ^4 := (div_le_iff₀ (by positivity)).mp (hD.le.trans hdd')
  have hx : Real.exp (Real.log (2*d) / 4)^4 = 2*d := by
    rw [← Real.exp_nat_mul, show ((4:ℕ):ℝ) * (Real.log (2*d) / 4) = Real.log (2*d) by
      push_cast; ring, Real.exp_log (by positivity)]
  apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) hγ.le
  rw [mul_pow, hx]
  have hr : ρ d ^ 4 = (β d)^2 := by
    rw [ρ, show (4:ℕ) = 2*2 by rfl, pow_mul, Real.sq_sqrt (β_pos hd).le]
  calc
    _ = 204800 * d / ((d:ℝ)-3)^2 := by
      unfold σ
      rw [show (2 * (2 * ρ d))^4 = 256 * (ρ d)^4 by ring, hr, β, θ]
      field_simp
      ring
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      have hsq : (d:ℝ)^2 ≤ 4*((d:ℝ)-3)^2 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg d),
        mul_le_mul_of_nonneg_left hsq (pow_nonneg hγ.le 4)]

/-- A factor of 2^h for summing over the possible sign strings is included. -/
theorem eventually_pref_absorb (γ : ℝ) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ B h : ℕ, 0 < B →
      (2 : ℝ)^h * (pref d (B+h) * (σ d)^h) ≤ Real.exp (seedCap C d B) * γ^h := by
  obtain ⟨C, hc, hcap⟩ := cap_absorb
  refine ⟨C, hc, ?_⟩
  filter_upwards [eventually_rate γ hγ, eventually_ge_atTop 401] with d hrate hd
  intro B h hb
  have hσ := σ_pos hd
  have hpre := (pref_le_exp hd (show 0 < B+h by omega)).trans
    (Real.exp_le_exp.mpr (hcap d B h hd hb))
  rw [Real.exp_add, Real.exp_nat_mul] at hpre
  calc
    _ ≤ 2^h * ((Real.exp (seedCap C d B) * Real.exp (Real.log (2*d) / 4)^h) * σ d ^ h) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpre (by positivity)) (by positivity)
    _ = Real.exp (seedCap C d B) * (2 * σ d * Real.exp (Real.log (2*d) / 4))^h := by
      simp only [mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrate h)
      (Real.exp_pos _).le

theorem eventually_fixed_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ B h : ℕ, 0 < B →
      (2 : ℝ)^h * (pref d (B+h) * (σ d)^h) ≤
        Real.exp (seedCap C d B) * (1 / 2^20)^h :=
  eventually_pref_absorb _ (by positivity)


/-- Abstract union over sign strings. The covering events may include the
condition that a predictable strategy agrees with the prescribed choices. -/
theorem uProb_sign_union {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {C γ : ℝ} {d B h : ℕ}
    (hprice : ∀ B h : ℕ, 0 < B →
      (2 : ℝ)^h * (pref d (B+h) * (σ d)^h) ≤ Real.exp (seedCap C d B) * γ^h)
    (hb : 0 < B) (E : Ω → Prop) (X : (Fin h → Bool) → Ω → Prop)
    (hcover : ∀ ω, E ω → ∃ s, X s ω)
    (hfixed : ∀ s, uProb (X s) ≤ pref d (B+h) * (σ d)^h) :
    uProb E ≤ min 1 (Real.exp (seedCap C d B) * γ^h) := by
  apply le_min (uProb_le_one E)
  refine le_trans ?_ (hprice B h hb)
  have hu := (uProb_biUnion_le univ X).trans
    (sum_le_sum (fun i _ => hfixed i))
  refine le_trans (uProb_mono (Q := fun ω => ∃ s ∈ univ, X s ω) ?_) ?_
  · intro ω hω
    obtain ⟨s,hs⟩ := hcover ω hω
    exact ⟨s, mem_univ _, hs⟩
  · simpa [Fintype.card_fun] using hu

end Caprace.Rates

