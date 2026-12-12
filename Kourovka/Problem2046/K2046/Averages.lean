import K2046.Means

/-! Universal property of a strongly proximal compact homogeneous space
with an amenable stabilizer. -/

noncomputable section
open Set Topology

namespace K2046

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The fixed-probability formulation of amenability for the ambient actions at hand. -/
def HasFixedMean (H : Subgroup G) : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [Nonempty Z]
    [MulAction G Z] [ContinuousSMul G Z],
    ∃ μ : Mean Z, ∀ g ∈ H, g • μ = μ

variable {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {x : X} {C : Set G}

omit [TopologicalSpace G] [ContinuousSMul G X] in
theorem minimal_of_transitive (ht : ∀ y : X, ∃ g ∈ C, g • x = y) :
    MinimalAction G X := by
  intro y
  apply Function.Surjective.denseRange
  intro z
  obtain ⟨a, _, rfl⟩ := ht y
  obtain ⟨b, _, rfl⟩ := ht z
  exact ⟨b * a⁻¹, by simp [mul_smul]⟩

omit [TopologicalSpace G] [TopologicalSpace X] [ContinuousSMul G X] in
private theorem orbit_eq_of_stab {Z : Type*} [MulAction G Z] {z : Z}
    (hz : ∀ a ∈ MulAction.stabilizer G x, a • z = z) {a b : G}
    (h : a • x = b • x) : a • z = b • z := by
  have hb := hz (b⁻¹ * a) (by rw [MulAction.mem_stabilizer_iff, mul_smul, h, inv_smul_smul])
  rw [mul_smul] at hb
  simpa using congrArg (fun t => b • t) hb

omit [TopologicalSpace X] [ContinuousSMul G X] in
theorem fixed_point_of_compact_transitive {Z : Type} [TopologicalSpace Z]
    [CompactSpace Z] [T2Space Z] [Nonempty Z] [MulAction G Z] [ContinuousSMul G Z]
    (hC : IsCompact C) (ht : ∀ y : X, ∃ g ∈ C, g • x = y)
    (hf : HasFixedMean (MulAction.stabilizer G x)) (hp : StronglyProximal G Z) :
    ∃ z : Z, ∀ a ∈ MulAction.stabilizer G x, a • z = z := by
  obtain ⟨μ, hμ⟩ := hf Z
  obtain ⟨z, hz⟩ := hp μ
  have hsub : Set.range (fun g : G => g • μ) ⊆ (fun g : G => g • μ) '' C := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨a, ha, hag⟩ := ht (g • x)
    exact ⟨a, ha, orbit_eq_of_stab hμ hag⟩
  obtain ⟨g, _, hg⟩ :=
    closure_minimal hsub (hC.image (Mean.continuous_orbit μ)).isClosed hz
  change g • μ = Mean.dirac z at hg
  have hdirac : Mean.dirac (g⁻¹ • z) = μ := by
    rw [← Mean.smul_dirac, ← hg, inv_smul_smul]
  refine ⟨g⁻¹ • z, fun a ha => Mean.dirac_injective ?_⟩
  rw [← Mean.smul_dirac, hdirac, hμ a ha]

theorem universalBoundary_of_compact_transitive [CompactSpace X] [T2Space X]
    (hC : IsCompact C) (ht : ∀ y : X, ∃ g ∈ C, g • x = y)
    (hf : HasFixedMean (MulAction.stabilizer G x))
    (hp : StronglyProximal G X) : UniversalBoundary G X := by
  refine ⟨minimal_of_transitive ht, hp, ?_⟩
  intro Z _ _ _ _ _ _ hm hpZ
  obtain ⟨z, hz⟩ := fixed_point_of_compact_transitive hC ht hf hpZ
  choose a ha hax using ht
  let f : X → Z := fun y => a y • z
  have hfx (g : G) : f (g • x) = g • z := orbit_eq_of_stab hz (hax _)
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have hq : IsQuotientMap (fun c : C => (c : G) • x) :=
    .of_surjective_continuous (fun y => ⟨⟨a y, ha y⟩, hax y⟩)
      (continuous_subtype_val.smul continuous_const)
  have hc : Continuous f := by
    apply hq.continuous_iff.mpr
    have heq : (f ∘ (fun c : C => (c : G) • x)) = fun c : C => (c : G) • z :=
      funext fun c => hfx c
    rw [heq]
    exact continuous_subtype_val.smul continuous_const
  refine ⟨f, hc, ?_, ?_⟩
  · have hsub : Set.range (fun g : G => g • z) ⊆ Set.range f := by
      rintro _ ⟨g, rfl⟩
      exact ⟨g • x, hfx g⟩
    exact fun w => closure_minimal hsub (isCompact_range hc).isClosed (hm z w)
  · intro g y
    rw [← hax y, ← mul_smul, hfx, hfx, mul_smul]

end K2046

end

/-! Fixed probability lemmas using compactness, Haar averages, and Cesàro averages. -/

noncomputable section
open Set Filter Topology

namespace K2046

variable {G : Type} [Group G] [TopologicalSpace G]
  {Z : Type} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]

def Fixed (S : Set G) (μ : Mean Z) : Prop :=
  ∀ s ∈ S, s • μ = μ

theorem isClosed_fixed (S : Set G) : IsClosed {μ : Mean Z | Fixed S μ} := by
  simp only [Fixed, Set.ofPred_forall]
  exact isClosed_iInter fun g => isClosed_iInter fun _ =>
    isClosed_eq (Mean.continuous_push g) continuous_id

theorem Fixed.smul {S : Set G} {μ : Mean Z} (h : Fixed S μ) {g : G}
    (hn : ∀ s ∈ S, g⁻¹ * s * g ∈ S) : Fixed S (g • μ) := by
  intro s hs
  have he := congrArg (fun m => g • m) (h _ (hn s hs))
  simpa [mul_smul] using he

/-- Extension of invariance under an arbitrary set normalized by the subgroup.
The continuous homomorphism allows the subgroup to be used inside a larger action. -/
def Averages (H : Subgroup G) : Prop :=
  ∀ ⦃B : Type⦄ [Group B] [TopologicalSpace B] (φ : G →* B), Continuous φ →
    ∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
      [MulAction B Z] [ContinuousSMul B Z] (S : Set B),
      (∀ a ∈ H, ∀ s ∈ S, (φ a)⁻¹ * s * φ a ∈ S) →
      ∀ μ : Mean Z, Fixed S μ → ∃ ν : Mean Z, Fixed S ν ∧ ∀ a ∈ H, φ a • ν = ν

theorem Averages.hasFixedMean {H : Subgroup G} (hH : Averages H) :
    HasFixedMean H := by
  intro Z _ _ _ _ _ _
  obtain ⟨ν, _, hν⟩ := hH (MonoidHom.id G) continuous_id (∅ : Set G)
    (by simp) (Classical.arbitrary (Mean Z)) (by simp [Fixed])
  exact ⟨ν, hν⟩

theorem Averages.map {B : Type} [Group B] [TopologicalSpace B] {H : Subgroup G}
    (hH : Averages H) {φ : G →* B} (hφ : Continuous φ) :
    Averages (H.map φ) := by
  intro D _ _ ψ hψ Z _ _ _ _ _ S hn μ hμ
  obtain ⟨ν, hv, hv'⟩ := hH (ψ.comp φ) (hψ.comp hφ) S
    (fun a ha => hn (φ a) ⟨a, ha, rfl⟩) μ hμ
  exact ⟨ν, hv, by rintro _ ⟨a, ha, rfl⟩; exact hv' a ha⟩

section Compact
open MeasureTheory

variable [CompactSpace Z] [T2Space Z]

omit [T2Space Z] in
private theorem compact_average
    (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K] (φ : K →* G) (hφ : Continuous φ)
    (S : Set G) (μ : Mean Z) (hμ : ∀ k, Fixed S (φ k • μ)) :
    ∃ ν : Mean Z, Fixed S ν ∧ ∀ k, φ k • ν = ν := by
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let V : TopologicalSpace.PositiveCompacts K := ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let m := Measure.haarMeasure V
  have : IsProbabilityMeasure m := ⟨Measure.haarMeasure_self⟩
  let F (f : C(Z, ℝ)) (k : K) : ℝ := (φ k • μ) f
  have hi (f : C(Z, ℝ)) : Integrable (F f) m := by
    have hc : Continuous (F f) :=
      (Mean.continuous_eval f).comp ((Mean.continuous_orbit μ).comp hφ)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiμ : IsMean (fun f => ∫ k, F f k ∂m) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [F]
    · intro f g
      simp only [F, Mean.map_add]
      exact integral_add (hi _) (hi _)
    · intro a f
      simp only [F, Mean.map_smul]
      exact integral_const_mul a _
    · intro f g hfg
      exact integral_mono (hi f) (hi g) fun k => (φ k • μ).mono hfg
  let ν : Mean Z := ⟨_, hiμ⟩
  have hn (f : C(Z, ℝ)) : ν f = ∫ k, F f k ∂m := rfl
  refine ⟨ν, ?_, ?_⟩
  · intro s hs
    apply Mean.ext
    intro f
    rw [Mean.smul_apply, hn, hn]
    exact integral_congr_ae (Eventually.of_forall fun k =>
      congrArg (fun p : Mean Z => p f) (hμ k s hs))
  · intro a
    apply Mean.ext
    intro f
    rw [Mean.smul_apply, hn, hn, ← integral_mul_left_eq_self (F f) a]
    apply integral_congr_ae
    filter_upwards with k
    simp only [F, map_mul, mul_smul]
    rfl

theorem Averages.compact [IsTopologicalGroup G] [T2Space G]
    {H : Subgroup G} (hc : IsCompact (H : Set G)) : Averages H := by
  intro B _ _ φ hφ Z _ _ _ _ _ S hn μ hμ
  let : CompactSpace H := isCompact_iff_compactSpace.mp hc
  obtain ⟨ν, hv, hu⟩ := compact_average H (φ.comp H.subtype)
    (hφ.comp continuous_subtype_val) S μ (fun k => hμ.smul (hn k k.property))
  exact ⟨ν, hv, fun a ha => hu ⟨a, ha⟩⟩

end Compact

namespace Mean

def cesaro (g : G) (μ : Mean Z) (n : ℕ) : Mean Z := by
  let m := fun f : C(Z, ℝ) =>
    (∑ i ∈ Finset.range (n + 1), (g ^ i • μ) f) / ((n : ℝ) + 1)
  refine ⟨m, ?_, ?_, ?_, ?_⟩
  · simp [m, show (n : ℝ) + 1 ≠ 0 by positivity]
  · intro f h
    simp only [m, Mean.map_add, Finset.sum_add_distrib, add_div]
  · intro a f
    simp only [m, Mean.map_smul, ← Finset.mul_sum, mul_div_assoc]
  · intro f h hfh
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => (g ^ i • μ).mono hfh)
      (by positivity)

theorem cesaro_apply (g : G) (μ : Mean Z) (n : ℕ) (f : C(Z, ℝ)) :
    cesaro g μ n f = (∑ i ∈ Finset.range (n + 1), (g ^ i • μ) f) / ((n : ℝ) + 1) :=
  rfl

theorem cesaro_diff (g : G) (μ : Mean Z) (n : ℕ) (f : C(Z, ℝ)) :
    (g • cesaro g μ n) f - cesaro g μ n f =
      ((g ^ (n + 1) • μ) f - μ f) / ((n : ℝ) + 1) := by
  rw [smul_apply, cesaro_apply, cesaro_apply, ← sub_div, ← Finset.sum_sub_distrib]
  have ht := Finset.sum_range_sub (fun i => (g ^ i • μ) f) (n + 1)
  simp only [pow_zero, one_smul, pow_succ', mul_smul] at ht
  rw [pow_succ' g n, mul_smul]
  exact congrArg (fun a : ℝ => a / ((n : ℝ) + 1)) ht

theorem tendsto_cesaro_diff [CompactSpace Z] (g : G) (μ : Mean Z) (f : C(Z, ℝ)) :
    Tendsto (fun n : ℕ => (g • cesaro g μ n) f - cesaro g μ n f) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun n : ℕ => (2 * ‖f‖) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  apply squeeze_zero_norm _ hdiv
  intro n
  rw [Real.norm_eq_abs, cesaro_diff, abs_div, abs_of_pos (show (0 : ℝ) < n + 1 by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (abs_sub _ _).trans (by
    rw [two_mul]
    exact add_le_add ((g ^ (n + 1) • μ).abs_le_norm _) (μ.abs_le_norm _))

end Mean

/-- A cluster point of the Cesàro averages fixes one more element, retaining
all fixed equations which are preserved by that element. -/
theorem fixed_insert [CompactSpace Z] (S : Set G) (g : G)
    (hstable : ∀ μ : Mean Z, Fixed S μ → Fixed S (g • μ))
    (μ : Mean Z) (hμ : Fixed S μ) :
    ∃ ν : Mean Z, Fixed S ν ∧ g • ν = ν := by
  have hp (n : ℕ) : Fixed S (g ^ n • μ) := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ', mul_smul]; exact hstable _ ih
  have hs (n : ℕ) : Fixed S (Mean.cesaro g μ n) := by
    intro s h
    apply Mean.ext
    intro f
    rw [Mean.smul_apply, Mean.cesaro_apply, Mean.cesaro_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun p : Mean Z => p f) (hp i s h)
  obtain ⟨ν, hv, hcl⟩ := (isClosed_fixed S (Z := Z)).isCompact.exists_clusterPt
    (f := Filter.map (Mean.cesaro g μ) atTop)
    (by
      rw [le_principal_iff, Filter.mem_map]
      exact Filter.mem_of_superset Filter.univ_mem fun n _ => hs n)
  refine ⟨ν, hv, ?_⟩
  apply Mean.ext
  intro f
  let D : Mean Z → ℝ := fun m => (g • m) f - m f
  have hc : Continuous D :=
    ((Mean.continuous_eval f).comp (Mean.continuous_push g)).sub (Mean.continuous_eval f)
  let l := 𝓝 ν ⊓ Filter.map (Mean.cesaro g μ) atTop
  have : l.NeBot := hcl
  have h1 : Tendsto D l (𝓝 (D ν)) := hc.continuousAt.mono_left inf_le_left
  have h2 : Tendsto D l (𝓝 0) := by
    apply Tendsto.mono_left _ inf_le_right
    rw [tendsto_map'_iff]
    exact Mean.tendsto_cesaro_diff g μ f
  exact sub_eq_zero.mp (tendsto_nhds_unique h1 h2)

end K2046

end

/-! Assembly lemmas for compact, abelian, and restricted-product averaging. -/

noncomputable section
open Set Topology

namespace K2046

variable {G : Type} [Group G] [TopologicalSpace G]
  {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [MulAction G Z] [ContinuousSMul G Z]

omit [CompactSpace Z] in
private theorem fixed_union {S T : Set G} {μ : Mean Z} :
    Fixed (S ∪ T) μ ↔ Fixed S μ ∧ Fixed T μ := by
  exact ⟨fun h => ⟨fun s hs => h s (Or.inl hs), fun t ht => h t (Or.inr ht)⟩,
    fun ⟨h, k⟩ g hg => hg.elim (h g) (k g)⟩

private theorem fixed_family {I : Type*} (S : Set G) (T : I → Set G)
    (μ : Mean Z) (hμ : Fixed S μ)
    (extend : ∀ i (J : Finset I), i ∉ J → ∀ ν : Mean Z,
      Fixed (S ∪ ⋃ j ∈ J, T j) ν →
      ∃ m : Mean Z, Fixed (S ∪ ⋃ j ∈ J, T j) m ∧ Fixed (T i) m) :
    ∃ ν : Mean Z, Fixed S ν ∧ ∀ i, Fixed (T i) ν := by
  classical
  have aux (J : Finset I) : ∃ ν : Mean Z, Fixed S ν ∧ ∀ j ∈ J, Fixed (T j) ν := by
    induction J using Finset.induction_on with
    | empty => exact ⟨μ, hμ, by simp⟩
    | @insert i J hi ih =>
      obtain ⟨ν, hv, hj⟩ := ih
      obtain ⟨m, h, k⟩ := extend i J hi ν (fixed_union.mpr ⟨hv, by
        intro b hb
        obtain ⟨j, hj', hbj⟩ := Set.mem_iUnion₂.mp hb
        exact hj j hj' b hbj⟩)
      obtain ⟨h0, h1⟩ := fixed_union.mp h
      refine ⟨m, h0, ?_⟩
      intro j hj'
      rcases Finset.mem_insert.mp hj' with rfl | hmem
      · exact k
      · exact fun b hb => h1 b (Set.mem_iUnion₂.mpr ⟨j, hmem, hb⟩)
  obtain ⟨ν, h, hj⟩ := (isClosed_fixed S (Z := Z)).isCompact.inter_iInter_nonempty
    (fun i => {m : Mean Z | Fixed (T i) m}) (fun i => isClosed_fixed _) (by
      intro J
      obtain ⟨ν, h, k⟩ := aux J
      exact ⟨ν, h, Set.mem_iInter₂.mpr k⟩)
  exact ⟨ν, h, Set.mem_iInter.mp hj⟩

private theorem commuting_fixed {I : Type*} (S : Set G) (f : I → G)
    (μ : Mean Z) (hμ : Fixed S μ)
    (hs : ∀ i (ν : Mean Z), Fixed S ν → Fixed S (f i • ν))
    (hc : ∀ i j (ν : Mean Z), Fixed S ν → f i • f j • ν = f j • f i • ν) :
    ∃ ν : Mean Z, Fixed S ν ∧ ∀ i, f i • ν = ν := by
  obtain ⟨ν, hv, hk⟩ := fixed_family S (fun i => {f i}) μ hμ (by
    intro i J _ ν hν
    obtain ⟨m, hm, he⟩ := fixed_insert _ (f i) (by
      intro m hm
      obtain ⟨h, k⟩ := fixed_union.mp hm
      apply fixed_union.mpr
      refine ⟨hs i m h, ?_⟩
      intro a ha
      obtain ⟨j, hj, hja⟩ := Set.mem_iUnion₂.mp ha
      rw [Set.mem_singleton_iff] at hja
      subst a
      rw [hc j i m h, k (f j) (Set.mem_iUnion₂.mpr ⟨j, hj, rfl⟩)]) ν hν
    exact ⟨m, hm, by intro a ha; rw [Set.mem_singleton_iff] at ha; rwa [ha]⟩)
  exact ⟨ν, hv, fun i => hk i (f i) rfl⟩

namespace Averages

theorem of_comm {H : Subgroup G} (h : ∀ a ∈ H, ∀ b ∈ H, Commute a b) :
    Averages H := by
  intro B _ _ φ _ Z _ _ _ _ _ S hn μ hμ
  obtain ⟨ν, hv, hk⟩ := commuting_fixed S (fun a : H => φ a) μ hμ
    (fun a _ h => h.smul (hn a a.property)) (by
      intro a b m _
      rw [← mul_smul, ← mul_smul, ← map_mul, ← map_mul, (h a a.property b b.property).eq])
  exact ⟨ν, hv, fun a ha => hk ⟨a, ha⟩⟩

/-- The union of the increasing compact subgroups contains all commutators.
On the means fixed by this union the remaining operators commute, so a second
averaging step gives invariance under the whole subgroup. -/
theorem of_compact_commutators [IsTopologicalGroup G] [T2Space G] {H : Subgroup G}
    (K : ℕ → Subgroup G) (hm : Monotone K)
    (hc : ∀ n, IsCompact (K n : Set G)) (hl : ∀ n, K n ≤ H)
    (hcomm : ∀ a ∈ H, ∀ b ∈ H, ∃ n, (a * b)⁻¹ * (b * a) ∈ K n) :
    Averages H := by
  intro B _ _ φ hφ Z _ _ _ _ _ S hn μ hμ
  let T (n : ℕ) := φ '' (K n : Set G)
  let U := ⋃ n, T n
  let A (n : ℕ) := {m : Mean Z | Fixed (S ∪ T n) m}
  have ha (n : ℕ) : IsClosed (A n) := isClosed_fixed _
  have hnz (n : ℕ) : (A n).Nonempty := by
    obtain ⟨m, hs, hx⟩ := compact (hc n) φ hφ S (fun a h => hn a (hl n h)) μ hμ
    exact ⟨m, fixed_union.mpr ⟨hs, by rintro _ ⟨a, h, rfl⟩; exact hx a h⟩⟩
  have hmono (n : ℕ) : A (n+1) ⊆ A n := by
    intro m h a ha
    apply h a
    rcases ha with ha | ⟨b, hb, rfl⟩
    · exact Or.inl ha
    · exact Or.inr ⟨b, hm (Nat.le_succ n) hb, rfl⟩
  obtain ⟨m, hm'⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A
    hmono hnz (ha 0).isCompact ha
  have hfix : Fixed (S ∪ U) m := by
    intro a ha
    rcases ha with h | h
    · exact Set.mem_iInter.mp hm' 0 a (Or.inl h)
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
      exact Set.mem_iInter.mp hm' n a (Or.inr hn)
  have hswap (a b : G) (ha : a ∈ H) (hb : b ∈ H)
      (ν : Mean Z) (hν : Fixed (S ∪ U) ν) :
      φ a • φ b • ν = φ b • φ a • ν := by
    obtain ⟨n, hn'⟩ := hcomm a ha b hb
    have hx := hν (φ ((a * b)⁻¹ * (b * a)))
      (Or.inr (Set.mem_iUnion.mpr ⟨n, _, hn', rfl⟩))
    have he := congrArg (fun v => φ (a * b) • v) hx
    rw [map_mul φ ((a * b)⁻¹) (b * a), map_inv, mul_smul, smul_inv_smul] at he
    simpa only [map_mul, mul_smul] using he.symm
  obtain ⟨ν, hv, hk⟩ := commuting_fixed (S ∪ U) (fun a : H => φ a) m hfix
    (by
      intro a ν hν
      apply fixed_union.mpr
      refine ⟨(fixed_union.mp hν).1.smul (hn a a.property), ?_⟩
      intro b hb
      obtain ⟨n, c, hc', rfl⟩ := Set.mem_iUnion.mp hb
      rw [hswap c a (hl n hc') a.property ν hν,
        hν (φ c) (Or.inr (Set.mem_iUnion.mpr ⟨n, c, hc', rfl⟩))])
    (fun a b => hswap a b a.property b.property)
  exact ⟨ν, (fixed_union.mp hv).1, fun a ha => hk ⟨a, ha⟩⟩

theorem pair {P Q H : Subgroup G} (hp : Averages P) (hq : Averages Q)
    (lp : P ≤ H) (lq : Q ≤ H)
    (hn : ∀ k ∈ Q, ∀ h ∈ P, k⁻¹ * h * k ∈ P)
    (hcov : ∀ g ∈ H, ∃ p ∈ P, ∃ q ∈ Q, p * q = g) : Averages H := by
  intro B _ _ φ hφ Z _ _ _ _ _ S hS μ hμ
  obtain ⟨ν, hv, hk⟩ := hp φ hφ S (fun a ha => hS a (lp ha)) μ hμ
  obtain ⟨m, hm, hq'⟩ := hq φ hφ (S ∪ φ '' (P : Set G)) (by
    intro k h s hs
    rcases hs with hs | ⟨b, hb, rfl⟩
    · exact Or.inl (hS k (lq h) s hs)
    · exact Or.inr ⟨_, hn k h b hb, by simp⟩) ν
    (fixed_union.mpr ⟨hv, by rintro _ ⟨b, hb, rfl⟩; exact hk b hb⟩)
  refine ⟨m, (fixed_union.mp hm).1, ?_⟩
  intro g hg
  obtain ⟨p, hp', q, hq'', rfl⟩ := hcov g hg
  rw [map_mul, mul_smul, hq' q hq'']
  exact hm _ (Or.inr ⟨p, hp', rfl⟩)

/-- The closed subgroup generated by commuting averaging subgroups has the
same averaging property. This is suited to the single slots in a restricted product. -/
theorem dense_family {I : Type*} {H : Subgroup G}
    (P : I → Subgroup G) (hp : ∀ i, Averages (P i)) (hl : ∀ i, P i ≤ H)
    (hc : ∀ i j, i ≠ j → ∀ a ∈ P i, ∀ b ∈ P j, Commute a b)
    (hgen : ∀ N : Subgroup G, IsClosed (N : Set G) → (∀ i, P i ≤ N) → H ≤ N) :
    Averages H := by
  intro B _ _ φ hφ Z _ _ _ _ _ S hn μ hμ
  let T (i : I) := φ '' (P i : Set G)
  obtain ⟨ν, hv, hk⟩ := fixed_family S T μ hμ (by
    intro i J hi m hm
    obtain ⟨v, hs, he⟩ := hp i φ hφ (S ∪ ⋃ j ∈ J, T j) (by
      intro a ha b hb
      rcases hb with h | h
      · exact Or.inl (hn a (hl i ha) b h)
      · obtain ⟨j, hj, c, hpc, rfl⟩ := Set.mem_iUnion₂.mp h
        have hne : i ≠ j := fun hij => hi (hij ▸ hj)
        have hcomm := hc i j hne a ha c hpc
        have heq : (φ a)⁻¹ * φ c * φ a = φ c := by
          rw [mul_assoc, ← map_mul, ← hcomm.eq, map_mul, inv_mul_cancel_left]
        rw [heq]
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, hj, c, hpc, rfl⟩)) m hm
    exact ⟨v, hs, by rintro _ ⟨a, ha, rfl⟩; exact he a ha⟩)
  let N := (MulAction.stabilizer B ν).comap φ
  have hclosed : IsClosed (N : Set G) :=
    isClosed_eq ((Mean.continuous_orbit ν).comp hφ) continuous_const
  have hle := hgen N hclosed (fun i a ha => hk i (φ a) ⟨a, ha, rfl⟩)
  exact ⟨ν, hv, fun a ha => hle ha⟩

end Averages
end K2046
