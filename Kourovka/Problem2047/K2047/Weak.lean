import K2047.Borel

noncomputable section
open Set Filter MeasureTheory Topology
namespace K2047

/-- Translates concentrating in shrinking balls converge weakly to the point mass.
The open-set criterion is the portmanteau theorem for probability measures. -/
theorem weak (ρ : Act) (h : concentrates ρ) (μ : ProbabilityMeasure X) (y : X) :
    (⟨Measure.dirac y, inferInstance⟩ : ProbabilityMeasure X) ∈
      closure (Set.range fun g : G => μ.map (ρ g)) := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have choose_g (r : ℝ) : ∃ g : G, 0 < r →
      1 - r < (μ : Measure X).real (ρ g ⁻¹' Metric.ball y r) := by
    by_cases hr : 0 < r
    · obtain ⟨g, hg⟩ := h μ _ Metric.isOpen_ball ⟨y, Metric.mem_ball_self hr⟩ r hr
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun hr' => (hr hr').elim⟩
  choose g hg using choose_g
  refine mem_closure_of_tendsto (X := ProbabilityMeasure X) (b := 𝓝[>] (0 : ℝ))
    (f := fun r => μ.map (ρ (g r)))
    ?_ (Eventually.of_forall fun r => ⟨g r, rfl⟩)
  apply tendsto_of_forall_isOpen_le_liminf'
  intro U hU
  change Measure.dirac y U ≤ _
  rw [Measure.dirac_apply' y hU.measurableSet]
  by_cases hy : y ∈ U
  · rw [Set.indicator_of_mem hy, Pi.one_apply]
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU y hy
    refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
    have ha' : a.toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal (ne_top_of_lt ha) ENNReal.one_ne_top).mpr ha
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [Ioo_mem_nhdsGT hδ, Ioo_mem_nhdsGT (sub_pos.mpr ha')] with r hr hr'
    rw [ProbabilityMeasure.map_apply' _ (ρ (g r)).continuous.measurable.aemeasurable
      hU.measurableSet]
    apply (ENNReal.toReal_le_toReal (ne_top_of_lt ha) (measure_ne_top _ _)).mp
    exact ((show a.toReal ≤ 1 - r by linarith [hr'.2]).trans (hg r hr.1).le).trans
      (measureReal_mono (Set.preimage_mono ((Metric.ball_subset_ball hr.2.le).trans hball)))
  · rw [Set.indicator_of_notMem hy]
    exact bot_le
end K2047
