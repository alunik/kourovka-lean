import K937.Basic

/-! The valuation topology, local compactness and joint continuity of an action. -/

noncomputable section

open Set Filter Metric Topology
open scoped Classical

namespace K937.DV

variable (F : DV)

def absV (x : F.K) : ℝ := if x = 0 then 0 else (2 : ℝ) ^ (-F.v x)

lemma absV_nonneg (x : F.K) : 0 ≤ F.absV x := by
  unfold absV
  split <;> positivity

lemma ge_absV (x : F.K) (i : ℤ) : F.Ge x i ↔ F.absV x ≤ (2 : ℝ) ^ (-i) := by
  by_cases hx : x = 0
  · rw [absV, ite_eq_left hx]
    exact iff_of_true (Or.inl hx) (by positivity)
  rw [Ge, or_iff_right hx, absV, ite_eq_right hx,
    zpow_le_zpow_iff_right₀ (show (1 : ℝ) < 2 by norm_num), neg_le_neg_iff]

def absolute : AbsoluteValue F.K ℝ where
  toFun := F.absV
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [absV, hx]
    by_cases hy : y = 0
    · simp [absV, hy]
    simp only [absV, ite_eq_right hx, ite_eq_right hy, ite_eq_right (mul_ne_zero hx hy), F.mul hx hy,
      neg_add, zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num)]
  nonneg' := F.absV_nonneg
  eq_zero' x := by
    by_cases hx : x = 0
    · simp [absV, hx]
    rw [absV, ite_eq_right hx]
    exact iff_of_false (zpow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)) hx
  add_le' x y := by
    by_cases hx : x = 0
    · simp [hx, absV]
    by_cases hy : y = 0
    · simp [hy, absV]
    rcases le_total (F.v x) (F.v y) with h | h
    · have hxy := (F.ge_absV _ _).mp (F.ge_add (F.ge_self x) (Or.inr h : F.Ge y (F.v x)))
      apply hxy.trans
      rw [show F.absV x = (2 : ℝ) ^ (-F.v x) from ite_eq_right hx]
      exact le_add_of_nonneg_right (F.absV_nonneg y)
    · have hxy := (F.ge_absV _ _).mp (F.ge_add (Or.inr h : F.Ge x (F.v y)) (F.ge_self y))
      apply hxy.trans
      rw [show F.absV y = (2 : ℝ) ^ (-F.v y) from ite_eq_right hy]
      exact le_add_of_nonneg_left (F.absV_nonneg x)

/-- The norm determined by the valuation, with a uniformizer of norm 1/2. -/
@[instance_reducible]
def nf : NontriviallyNormedField F.K where
  toNormedField := F.absolute.toNormedField
  non_trivial := by
    obtain ⟨t, ht, hv⟩ := F.unif
    refine ⟨t⁻¹, ?_⟩
    change 1 < F.absV t⁻¹
    rw [absV, ite_eq_right (inv_ne_zero ht), F.inv ht, hv]
    norm_num

theorem ge_dist (x y : F.K) (i : ℤ) : letI := F.nf
    F.Ge (x - y) i ↔ dist x y ≤ (2 : ℝ) ^ (-i) := by
  let _ := F.nf
  rw [dist_eq_norm_sub]
  exact F.ge_absV (x - y) i

private lemma small_radius {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, (2 : ℝ) ^ (-(n : ℤ)) < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (2 : ℝ)⁻¹ < 1 by norm_num)
  exact ⟨n, by simpa [zpow_neg, inv_pow] using hn⟩

private def vb (a : F.K) (n : ℕ) : Set F.K := {z | F.Ge (z - a) n}

/-- There are at most two choices of the next residue digit. -/
private lemma split_ball (a : F.K) (n : ℕ) :
    ∃ b, F.vb a n ⊆ F.vb a (n + 1) ∪ F.vb b (n + 1) := by
  obtain ⟨t, ht, hv⟩ := F.unif
  let d := t ^ n
  have hd : d ≠ 0 := pow_ne_zero _ ht
  have hdv : F.v d = n := by simp [d, F.pow ht, hv]
  refine ⟨a + d, ?_⟩
  intro z hz
  change F.Ge (z - a) n at hz
  by_cases hg : F.Ge (z - a) ((n + 1 : ℕ) : ℤ)
  · exact Or.inl hg
  right
  have hne : z - a ≠ 0 := fun he => hg (Or.inl he)
  have hvz : F.v (z - a) = n := by
    have hlo := Or.resolve_left hz hne
    have hhi : ¬ ((n + 1 : ℕ) : ℤ) ≤ F.v (z - a) := fun h => hg (Or.inr h)
    omega
  change F.Ge (z - (a + d)) ((n + 1 : ℕ) : ℤ)
  have he : z - (a + d) = (z - a) + d := by
    calc
      _ = (z - a) + -d := by abel
      _ = _ := by rw [F.neg d]
  rw [he]
  rcases F.res hne hd (hvz.trans hdv.symm) with hz0 | hzlt
  · exact Or.inl hz0
  · exact Or.inr (by omega)

/-- A common point witnesses compatibility of the two centers. -/
private lemma compatible {z a b : F.K} {i j : ℕ} (hza : z ∈ F.vb a i)
    (hzb : z ∈ F.vb b j) (h : i ≤ j) : F.Ge (b - a) i := by
  rw [show b - a = (z - a) - (z - b) by abel]
  exact F.ge_sub hza (F.ge_mono hzb (by omega))

/-- A diagonal limit for all compatible centers suffices for properness. -/
theorem proper (hdiag : ∀ x : ℕ → F.K,
    (∀ i j : ℕ, i ≤ j → F.Ge (x j - x i) i) →
    ∃ y, ∀ i : ℕ, F.Ge (y - x i) i) : letI := F.nf
    ProperSpace F.K := by
  let _ := F.nf
  have hc (c : F.K) : IsCompact (F.vb c 0) := by
    apply isCompact_iff_ultrafilter_le_nhds'.mpr
    intro u hu
    have h0 : F.vb c 0 ∈ (u : Filter F.K) := hu
    have step (n : ℕ) : ∃ a, F.vb a n ∈ (u : Filter F.K) := by
      induction n with
      | zero => exact ⟨c, h0⟩
      | succ n ih =>
        obtain ⟨a, ha⟩ := ih
        obtain ⟨b, hab⟩ := F.split_ball a n
        have hmem : F.vb a (n + 1) ∪ F.vb b (n + 1) ∈ u := mem_of_superset ha hab
        rcases Ultrafilter.union_mem_iff.mp hmem with h | h
        · exact ⟨a, h⟩
        · exact ⟨b, h⟩
    choose x hx using step
    have hcompat (i j : ℕ) (h : i ≤ j) : F.Ge (x j - x i) i := by
      obtain ⟨z, hzi, hzj⟩ := Filter.nonempty_of_mem (inter_mem (hx i) (hx j))
      exact F.compatible hzi hzj h
    obtain ⟨y, hy⟩ := hdiag x hcompat
    refine ⟨y, ?_, ?_⟩
    · obtain ⟨z, hzc, hzx⟩ := Filter.nonempty_of_mem (inter_mem h0 (hx 0))
      change F.Ge (y - c) ↑(0 : ℕ)
      rw [show y - c = (y - x 0) + (x 0 - c) by abel]
      exact F.ge_add (hy 0) (F.compatible hzc hzx le_rfl)
    · apply Metric.nhds_basis_ball.ge_iff.mpr
      intro ε hε
      obtain ⟨n, hn⟩ := small_radius hε
      apply mem_of_superset (hx n)
      intro z hz
      apply Metric.mem_ball.mpr
      apply lt_of_le_of_lt _ hn
      apply (F.ge_dist z y n).mp
      rw [show z - y = (z - x n) - (y - x n) by abel]
      exact F.ge_sub hz (hy n)
  have : WeaklyLocallyCompactSpace F.K := by
    refine ⟨fun c => ⟨F.vb c 0, hc c, ?_⟩⟩
    have hb : F.vb c 0 = Metric.closedBall c 1 := by
      ext z
      simp [vb, F.ge_dist, Metric.mem_closedBall]
    rw [hb]
    exact Metric.closedBall_mem_nhds _ zero_lt_one
  exact ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F.K

/-- A valuation-preserving action is jointly continuous as soon as elements
close to the identity act trivially to high precision on bounded balls. -/
theorem continuous_action {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    (ρ : P →* (F.K ≃+* F.K)) (hρ : ∀ p x, F.v (ρ p x) = F.v x)
    (h : ∀ i : ℕ, ∃ V ∈ 𝓝 (1 : P), ∀ p ∈ V, ∀ x, F.Ge x (-(i : ℤ)) →
      F.Ge (ρ p x - x) i) : letI := F.nf
    Continuous (fun z : P × F.K => ρ z.1 z.2) := by
  let _ := F.nf
  have iso (p : P) {x : F.K} {j : ℤ} (hx : F.Ge x j) : F.Ge (ρ p x) j := by
    rcases hx with rfl | hx
    · exact Or.inl (map_zero _)
    · exact Or.inr (by rw [hρ]; exact hx)
  apply Metric.continuous_iff'.mpr
  rintro ⟨p, x⟩ ε hε
  obtain ⟨n, hn⟩ := small_radius hε
  let i := max n (-F.v x).toNat
  obtain ⟨V, hV, hV'⟩ := h i
  have hp : Tendsto (fun z : P × F.K => p⁻¹ * z.1) (𝓝 (p, x)) (𝓝 1) := by
    have hc : Continuous (fun z : P × F.K => p⁻¹ * z.1) := continuous_const.mul continuous_fst
    simpa only [inv_mul_cancel] using hc.tendsto (p, x)
  have hx := (continuous_snd.tendsto (p, x)).eventually_mem
    (Metric.closedBall_mem_nhds x (show 0 < (2 : ℝ) ^ (-(n : ℤ)) by positivity))
  filter_upwards [hp.eventually_mem hV, hx] with z hz hz'
  apply lt_of_le_of_lt _ hn
  apply (F.ge_dist (ρ z.1 z.2) (ρ p x) n).mp
  have h1 := iso z.1 ((F.ge_dist z.2 x n).mpr hz')
  have h2 := iso p (F.ge_mono (hV' _ hz x (Or.inr (by dsimp [i]; omega)))
    (show (n : ℤ) ≤ i by dsimp [i]; omega))
  have he : ρ p (ρ (p⁻¹ * z.1) x) = ρ z.1 x := by
    change (ρ p * ρ (p⁻¹ * z.1)) x = _
    rw [← map_mul, mul_inv_cancel_left]
  rw [map_sub] at h1
  rw [map_sub, he] at h2
  rw [show ρ z.1 z.2 - ρ p x = (ρ z.1 z.2 - ρ z.1 x) + (ρ z.1 x - ρ p x) by abel]
  exact F.ge_add h1 h2

end K937.DV
