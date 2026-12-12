import K2046.Means

/-! Strong proximality from compression off a small continuous error, with a
finite-coordinate criterion for a product action. -/

noncomputable section
open Set Topology

namespace K2046

variable {X : Type*} [TopologicalSpace X]

theorem Mean.map_sum {I : Type*} (μ : Mean X) (s : Finset I) (f : I → C(X, ℝ)) :
    μ (∑ i ∈ s, f i) = ∑ i ∈ s, μ (f i) := _root_.map_sum μ.linear _ _

variable {G : Type*} [Group G] [TopologicalSpace G] [MulAction G X] [ContinuousSMul G X]

/-- Every open neighborhood of the target admits compression outside
an exceptional set majorized by a continuous function of arbitrarily small mean. -/
def CompressesAt (μ : Mean X) (x : X) (G : Type*) [Group G] [MulAction G X] : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U → ∀ δ : ℝ, 0 < δ →
    ∃ (g : G) (b : C(X, ℝ)), μ b ≤ δ ∧
      (∀ y, 0 ≤ b y) ∧ ∀ y, g • y ∉ U → 1 ≤ b y

section Compact
variable [CompactSpace X] {μ : Mean X} {x : X}

private theorem approx_nonnegative (h : CompressesAt μ x G)
    (f : C(X, ℝ)) (hx : f x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : G, (g • μ) f < ε := by
  let U := {y | f y < ε / 2}
  have hU : IsOpen U := isOpen_lt f.continuous continuous_const
  have hxU : x ∈ U := by change f x < ε / 2; rw [hx]; positivity
  have hb : 0 < ‖f‖ + 1 := by positivity
  obtain ⟨g, b, hμ, hb0, hbad⟩ := h U hU hxU (ε / 2 / (‖f‖+1)) (by positivity)
  refine ⟨g, ?_⟩
  have hle : μ (Mean.pull g f) ≤ μ (ContinuousMap.const X (ε/2) + ‖f‖ • b) := by
    apply μ.mono
    intro y
    change f (g • y) ≤ ε / 2 + ‖f‖ * b y
    by_cases hy : g • y ∈ U
    · exact (show f (g • y) < ε / 2 from hy).le.trans
        (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (hb0 y)))
    · have h1 : f (g • y) ≤ ‖f‖ :=
        (le_abs_self _).trans (by simpa using f.norm_coe_le_norm (g • y))
      exact h1.trans ((le_mul_of_one_le_right (norm_nonneg _) (hbad y hy)).trans
        (le_add_of_nonneg_left (by positivity)))
  rw [Mean.smul_apply]
  refine lt_of_le_of_lt hle ?_
  rw [Mean.map_add, Mean.map_const, Mean.map_smul]
  have hle' := mul_le_mul_of_nonneg_left hμ (norm_nonneg f)
  have hlt : ‖f‖ * (ε / 2 / (‖f‖+1)) < ε / 2 := by
    rw [← mul_div_assoc, div_lt_iff₀ hb]
    nlinarith
  linarith

/-- Minimize the sum of absolute errors for any finite family of test functions
on the compact orbit closure. Compression makes the minimum zero. Compactness
then realizes all the equations at once. -/
theorem dirac_mem_orbit_closure (h : CompressesAt μ x G) :
    Mean.dirac x ∈ closure (Set.range (fun g : G => g • μ)) := by
  let O := closure (Set.range (fun g : G => g • μ))
  have hc : IsCompact O := isClosed_closure.isCompact
  have ho (g : G) : g • μ ∈ O := subset_closure ⟨g, rfl⟩
  let E (f : C(X, ℝ)) : C(X, ℝ) :=
    ⟨fun y => |f y - f x|, (f.continuous.sub continuous_const).abs⟩
  have he (f : C(X, ℝ)) (y : X) : 0 ≤ E f y := abs_nonneg _
  obtain ⟨ν, hν, hz⟩ := hc.inter_iInter_nonempty
    (fun f : C(X, ℝ) => {m : Mean X | m (E f) = 0})
    (fun f => isClosed_eq (Mean.continuous_eval _) continuous_const) (by
      intro J
      let F := ∑ f ∈ J, E f
      have hFx : F x = 0 := by
        unfold F
        rw [ContinuousMap.sum_apply]
        exact Finset.sum_eq_zero fun f _ => by simp [E]
      obtain ⟨m, hm, hmin⟩ := hc.exists_isMinOn ⟨_, ho 1⟩ (Mean.continuous_eval F).continuousOn
      have hle : m F ≤ 0 := by
        by_contra! hpos
        obtain ⟨g, hg⟩ := approx_nonnegative h F hFx hpos
        exact (not_lt_of_ge (hmin (ho g))) hg
      have hsum : (∑ f ∈ J, m (E f)) ≤ 0 := by rw [← m.map_sum]; exact hle
      refine ⟨m, hm, Set.mem_iInter₂.mpr ?_⟩
      intro f hf
      exact le_antisymm ((Finset.single_le_sum (f := fun f => m (E f))
        (fun f _ => m.nonneg (he f)) hf).trans hsum) (m.nonneg (he f)))
  have hdir : ν = Mean.dirac x := by
    apply Mean.ext
    intro f
    have he0 : ν (E f) = 0 := Set.mem_iInter.mp hz f
    have h1 := ν.mono (f := f - ContinuousMap.const X (f x)) (g := E f)
      (fun y => le_abs_self (f y - f x))
    have h2 := ν.mono (f := ContinuousMap.const X (f x) - f) (g := E f)
      (fun y => by change f x - f y ≤ |f y - f x|; rw [abs_sub_comm]; exact le_abs_self _)
    rw [Mean.map_sub, Mean.map_const, he0] at h1 h2
    rw [Mean.dirac_apply]
    linarith
  exact hdir ▸ hν

end Compact

section Product

variable {Y : Type*} [TopologicalSpace Y] {L : Type*} [Group L] [MulAction L Y]

private theorem compress_coord (A : ℕ → Set Y) (hc : ∀ n, IsClopen (A n))
    (hd : Pairwise fun i j => Disjoint (A i) (A j))
    (hmove : ∀ u : Set Y, IsOpen u → u.Nonempty → ∀ n, ∃ l : L, ∀ y, y ∉ A n → l • y ∈ u)
    (μ : Mean X) (p : X → Y) (hp : Continuous p) {U : Set Y}
    (ho : IsOpen U) (hn : U.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ (l : L) (b : C(X, ℝ)), μ b ≤ ε ∧
      (∀ y, 0 ≤ b y) ∧ ∀ y, l • p y ∉ U → 1 ≤ b y := by
  classical
  let b (n : ℕ) : C(X, ℝ) := ⟨(p ⁻¹' A n).indicator (fun _ => 1),
    ((hc n).preimage hp).continuous_indicator continuous_const⟩
  have h0 (n : ℕ) (y : X) (hy : p y ∉ A n) : b n y = 0 :=
    Set.indicator_of_notMem (show y ∉ p ⁻¹' A n from hy) (fun _ : X => (1 : ℝ))
  have h1 (n : ℕ) (y : X) (hy : p y ∈ A n) : b n y = 1 :=
    Set.indicator_of_mem (show y ∈ p ⁻¹' A n from hy) (fun _ : X => (1 : ℝ))
  have hs (J : Finset ℕ) : (∑ n ∈ J, μ (b n)) ≤ 1 := by
    rw [← μ.map_sum, ← μ.map_one]
    apply μ.mono
    intro y
    rw [ContinuousMap.sum_apply]
    change _ ≤ (1 : ℝ)
    by_cases h : ∃ i ∈ J, p y ∈ A i
    · obtain ⟨i, hi, hiy⟩ := h
      rw [Finset.sum_eq_single_of_mem i hi (fun j _ hji =>
        h0 j y (fun hj => Set.disjoint_left.mp (hd hji) hj hiy)), h1 i y hiy]
    · rw [Finset.sum_eq_zero (fun i hi => h0 i y (fun he => h ⟨i, hi, he⟩))]
      exact zero_le_one
  have hex : ∃ n, μ (b n) ≤ ε := by
    by_contra! h
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have hsum : (N : ℝ) * ε ≤ ∑ i ∈ Finset.range N, μ (b i) := by
      simpa using Finset.sum_le_sum (s := Finset.range N) (fun i _ => (h i).le)
    exact (not_lt_of_ge (hsum.trans (hs _))) ((div_lt_iff₀ hε).mp hN)
  obtain ⟨n, hμ⟩ := hex
  obtain ⟨l, hl⟩ := hmove U ho hn n
  refine ⟨l, b n, hμ, ?_, ?_⟩
  · intro y
    by_cases hy : p y ∈ A n
    · rw [h1 n y hy]; exact zero_le_one
    · rw [h0 n y hy]
  · intro y hy
    exact (h1 n y (Classical.byContradiction fun h => hy (hl _ h))).ge

theorem stronglyProximal_product {I : Type*} [CompactSpace Y] [Nonempty Y]
    [MulAction G ((I → Y) × Y)] [ContinuousSMul G ((I → Y) × Y)]
    (A : ℕ → Set Y) (hc : ∀ n, IsClopen (A n))
    (hd : Pairwise fun i j => Disjoint (A i) (A j))
    (hmove : ∀ u : Set Y, IsOpen u → u.Nonempty → ∀ n, ∃ l : L, ∀ y, y ∉ A n → l • y ∈ u)
    (hrealize : ∀ (J : Finset I) (f : I → L) (l : L), ∃ g : G, ∀ x : (I → Y) × Y,
      (∀ i ∈ J, (g • x).1 i = f i • x.1 i) ∧ (g • x).2 = l • x.2) :
    StronglyProximal G ((I → Y) × Y) := by
  classical
  intro μ
  let y := Classical.arbitrary Y
  refine ⟨(fun _ => y, y), dirac_mem_orbit_closure ?_⟩
  intro U hU hu δ hδ
  obtain ⟨V, W, hV, hv, hW, hw, hsub⟩ := mem_nhds_prod_iff'.mp (hU.mem_nhds hu)
  obtain ⟨J, u, hJ, hJu⟩ := isOpen_pi_iff.mp hV _ hv
  let ε := δ / ((J.card : ℝ) + 1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨l, b, hb, hb0, he⟩ := compress_coord A hc hd hmove μ Prod.snd continuous_snd
    hW ⟨_, hw⟩ hε
  let u' (i : I) := if i ∈ J then u i else Set.univ
  have hu' (i : I) : IsOpen (u' i) ∧ (u' i).Nonempty := by
    by_cases hi : i ∈ J
    · simpa [u', hi] using And.intro (hJ i hi).1 (show (u i).Nonempty from ⟨_, (hJ i hi).2⟩)
    · simp [u', hi]
  choose f c hcμ hc0 hc1 using fun i : I => compress_coord A hc hd hmove μ
    (fun x => x.1 i) ((continuous_apply i).comp continuous_fst)
    (hu' i).1 (hu' i).2 hε
  obtain ⟨g, hg⟩ := hrealize J f l
  refine ⟨g, b + ∑ i ∈ J, c i, ?_, ?_, ?_⟩
  · rw [Mean.map_add, Mean.map_sum]
    have hsum : (∑ i ∈ J, μ (c i)) ≤ J.card * ε := by
      simpa using Finset.sum_le_sum (s := J) (fun i _ => hcμ i)
    refine (add_le_add hb hsum).trans ?_
    have hden : (J.card : ℝ) + 1 ≠ 0 := by positivity
    have hmul : ε * ((J.card : ℝ) + 1) = δ := div_mul_cancel₀ δ hden
    linarith
  · intro x
    rw [ContinuousMap.add_apply, ContinuousMap.sum_apply]
    exact add_nonneg (hb0 _) (Finset.sum_nonneg fun i _ => hc0 i x)
  · intro x hx
    rw [ContinuousMap.add_apply, ContinuousMap.sum_apply]
    by_contra! h
    apply hx
    apply hsub
    constructor
    · apply hJu
      intro i hi
      rw [(hg x).1 i hi]
      by_contra hi'
      have hle : 1 ≤ c i x := hc1 i x (by simpa [u', show i ∈ J from hi] using hi')
      exact (not_le_of_gt h) (hle.trans ((Finset.single_le_sum (f := fun i => c i x)
        (fun i _ => hc0 i x) hi).trans (le_add_of_nonneg_left (hb0 x))))
    · rw [(hg x).2]
      by_contra hx'
      exact (not_le_of_gt h) ((he x hx').trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hc0 i x)))

end Product
end K2046
