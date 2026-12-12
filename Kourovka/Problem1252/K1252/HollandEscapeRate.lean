import K1252.PathMap

/-!
Along a sequence escaping to time zero or to either end of the line, the
secant slopes of every generator between two words based at the observation
point tend to one. The words need only stay within a fixed distance of it.
-/

set_option autoImplicit false
noncomputable section
namespace K1252.Path
open Filter Topology Set

variable {ι : Type} {d : ι → ℝ → ℝ}

theorem word_bound (hd : ∀ i, Controlled (d i)) (w : FreeGroup ι) :
    ∃ C : ℝ, ∀ t x : ℝ, |path hd t w x - x| ≤ C := by
  induction w using FreeGroup.induction_on with
  | one =>
    exact ⟨0, fun t x => by rw [(path_action hd t).one, sub_self, abs_zero]⟩
  | of i =>
    obtain ⟨M,hM⟩ := (hd i).bounded
    refine ⟨M,fun t x => ?_⟩
    rw [path_of, Controlled.iso_apply, add_sub_cancel_left, abs_mul,
      abs_of_nonneg (phase_mem t).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (phase_mem t).2).trans (hM x)
  | inv_of i h =>
    obtain ⟨M,hM⟩ := h
    refine ⟨M,fun t x => ?_⟩
    have hm := hM t (path hd t (FreeGroup.of i)⁻¹ x)
    rw [← (path_action hd t).mul, inv_mul_cancel, (path_action hd t).one, abs_sub_comm] at hm
    exact hm
  | mul a b ha hb =>
    obtain ⟨A,hA⟩ := ha
    obtain ⟨B,hB⟩ := hb
    refine ⟨B + A,fun t x => ?_⟩
    rw [(path_action hd t).mul]
    exact (abs_sub_le _ _ _).trans (add_le_add (hB t _) (hA t _))

variable {f : ℝ → ℝ}

theorem Controlled.deriv_tails (hf : Controlled f) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ x, R < |x| → |deriv f x| < ε := by
  have hp : ∀ᶠ x in atTop, |deriv f x| < ε := by
    simpa only [Real.norm_eq_abs, abs_zero] using
      (hf.deriv_top.norm.eventually (gt_mem_nhds (show ‖(0 : ℝ)‖ < ε by simpa)))
  have hn : ∀ᶠ x in atBot, |deriv f x| < ε := by
    simpa only [Real.norm_eq_abs, abs_zero] using
      (hf.deriv_bot.norm.eventually (gt_mem_nhds (show ‖(0 : ℝ)‖ < ε by simpa)))
  obtain ⟨A,hA⟩ := eventually_atTop.1 hp
  obtain ⟨B,hB⟩ := eventually_atBot.1 hn
  refine ⟨max A (-B),fun x hx => ?_⟩
  rcases lt_abs.mp hx with h | h
  · exact hA x ((le_max_left _ _).trans h.le)
  · exact hB x (by linarith [le_max_right A (-B)])

theorem Controlled.deriv_bounded (hf : Controlled f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, |deriv f x| ≤ C := by
  obtain ⟨R,hR⟩ := hf.deriv_tails zero_lt_one
  have hc : Continuous (deriv f) :=
    continuous_iff_continuousAt.mpr fun x => (hf.analytic x).deriv.continuousAt
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun x => ?_⟩
  rcases lt_or_ge R |x| with h | h
  · exact (hR x h).le.trans (le_max_left _ _)
  · exact (hB x (abs_le.mp h)).trans (le_max_right _ _)

/-- Escape from every compact rectangle bounded away from time zero. -/
def Escaping (t p : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ R : ℝ, ∀ᶠ n in atTop, t n < δ ∨ R < |p n|

variable {t p x y : ℕ → ℝ}

theorem Escaping.comp (h : Escaping t p) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Escaping (t ∘ φ) (p ∘ φ) :=
  fun δ hδ R => hφ.tendsto_atTop.eventually (h δ hδ R)

theorem Escaping.near (h : Escaping t p) {C : ℝ} (hc : ∀ n, |x n - p n| ≤ C) :
    Escaping t x := by
  intro δ hδ R
  filter_upwards [h δ hδ (R+C)] with n hn
  refine hn.imp_right fun hlt => ?_
  have hle := abs_sub_le (p n) (x n) 0
  rw [sub_zero,sub_zero,abs_sub_comm (p n) (x n)] at hle
  linarith [hc n]

theorem Escaping.deriv_limit (h : Escaping t x) (ht : ∀ n, t n ∈ Ioc (0:ℝ) 1)
    (hf : Controlled f) : Tendsto (fun n => t n * deriv f (x n)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := hf.deriv_bounded
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R,hR⟩ := hf.deriv_tails hε
  filter_upwards [h (ε / C) (div_pos hε hC) R] with n hn
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos (ht n).1]
  rcases hn with h' | h'
  · exact (mul_le_mul_of_nonneg_left (hb _) (ht n).1.le).trans_lt
      ((lt_div_iff₀ hC).mp h')
  · exact (mul_le_of_le_one_left (abs_nonneg _) (ht n).2).trans_lt (hR _ h')

private theorem secant (hf : Controlled f) {a b : ℝ} (hne : a ≠ b) :
    ∃ c, (c ∈ Icc a b ∨ c ∈ Icc b a) ∧ deriv f c = (f a - f b) / (a - b) := by
  have hd : Differentiable ℝ f := fun x => (hf.analytic x).differentiableAt
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope f h hd.continuous.continuousOn hd.differentiableOn
    refine ⟨c,Or.inl (Ioo_subset_Icc_self hc),he.trans ?_⟩
    rw [← neg_div_neg_eq,neg_sub,neg_sub]
  · obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope f h hd.continuous.continuousOn hd.differentiableOn
    exact ⟨c,Or.inr (Ioo_subset_Icc_self hc),he⟩

theorem Escaping.slope (h : Escaping t p) (ht : ∀ n, t n ∈ Ioc (0:ℝ) 1)
    (hf : Controlled f) {A B : ℝ} (hx : ∀ n, |x n - p n| ≤ A)
    (hy : ∀ n, |y n - p n| ≤ B) (hne : ∀ n, x n ≠ y n) :
    Tendsto (fun n => ((x n + t n * f (x n)) - (y n + t n * f (y n))) / (x n - y n))
      atTop (𝓝 1) := by
  choose c hc he using fun n => secant hf (hne n)
  have hc' : Escaping t c := by
    refine h.near (C := max A B) (fun n => ?_)
    have h₁ := abs_le.mp ((hx n).trans (le_max_left A B))
    have h₂ := abs_le.mp ((hy n).trans (le_max_right A B))
    rw [abs_le]
    rcases hc n with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩ <;> constructor <;> linarith
  have hu : Tendsto (fun n => 1 + t n * deriv f (c n)) atTop (𝓝 1) := by
    simpa only [add_zero] using (hc'.deriv_limit ht hf).const_add 1
  refine hu.congr fun n => ?_
  rw [he]
  field_simp [sub_ne_zero.mpr (hne n)]
  ring

end K1252.Path

#print axioms K1252.Path.Escaping.slope
