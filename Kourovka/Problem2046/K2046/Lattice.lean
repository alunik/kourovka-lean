import Mathlib

/-! # Uniform lattices from compact open fundamental subgroups

An exact factorization by a subgroup Γ and a compact open subgroup J gives a
discrete Γ and a compact left-coset space. Translating J on the right preserves
its role as a left Γ-domain, so uniqueness of normalized Haar measure gives
right invariance. This lets us transfer the measure to the coset space.
-/

noncomputable section
open Set MeasureTheory TopologicalSpace

namespace K2046

variable {G : Type} [Group G] [TopologicalSpace G]

/-- Every element is a unique product of an element of Γ and one of J. -/
def ExactDomain (Γ J : Subgroup G) : Prop :=
  IsCompact (J : Set G) ∧ IsOpen (J : Set G) ∧ ∀ g : G, ∃! γ : Γ, γ.val⁻¹ * g ∈ J

/-- Discreteness, cocompactness, and an invariant probability on the Borel
sets of the coset space. No normality is required. -/
def IsUniformLattice (Γ : Subgroup G) : Prop :=
  DiscreteTopology Γ ∧ CompactSpace (G ⧸ Γ) ∧
    (letI : MeasurableSpace (G ⧸ Γ) := borel (G ⧸ Γ)
     ∃ μ : Measure (G ⧸ Γ), IsProbabilityMeasure μ ∧ SMulInvariantMeasure G (G ⧸ Γ) μ)

namespace ExactDomain
variable {Γ J : Subgroup G}

private theorem rightUnique (h : ExactDomain Γ J) (x : G) :
    ∃! γ : Γ, x * γ.val ∈ J := by
  obtain ⟨γ, hγ, hu⟩ := h.2.2 x⁻¹
  refine ⟨γ, ?_, fun δ hδ => hu δ ?_⟩
  · rwa [← mul_inv_rev, J.inv_mem_iff] at hγ
  · change δ.val⁻¹ * x⁻¹ ∈ J
    rw [← mul_inv_rev, J.inv_mem_iff]
    exact hδ

theorem compactSpace (h : ExactDomain Γ J) : CompactSpace (G ⧸ Γ) := by
  have him : (QuotientGroup.mk : G → G ⧸ Γ) '' (J : Set G) = univ := by
    apply eq_univ_of_forall
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨γ, hγ⟩ := (h.rightUnique x).exists
    exact ⟨x * γ.val, hγ, QuotientGroup.mk_mul_of_mem x γ.property⟩
  apply isCompact_univ_iff.mp
  rw [← him]
  exact h.1.image QuotientGroup.continuous_mk

variable [IsTopologicalGroup G]

theorem discreteTopology (h : ExactDomain Γ J) : DiscreteTopology Γ := by
  have he : (Subtype.val : Γ → G) ⁻¹' (J : Set G) = {1} := by
    ext γ
    change γ.val ∈ J ↔ γ = 1
    constructor
    · intro hγ
      apply (h.rightUnique 1).unique
      · simpa using hγ
      · simp
    · rintro rfl
      simp
  apply discreteTopology_iff_isOpen_singleton_one.mpr
  rw [← he]
  exact h.2.1.preimage continuous_subtype_val

variable [SecondCountableTopology G]

theorem countable (h : ExactDomain Γ J) : Countable Γ := by
  have := h.discreteTopology
  exact countable_of_Lindelof_of_discrete

private def positiveCompact (h : ExactDomain Γ J) : PositiveCompacts G :=
  ⟨⟨J, h.1⟩, by rw [h.2.1.interior_eq]; exact ⟨1, J.one_mem⟩⟩

section Measure
variable [MeasurableSpace G] [BorelSpace G]

omit [SecondCountableTopology G] in
/-- A right translate of J is another left Γ-domain for the same measure. -/
private theorem leftDomain (h : ExactDomain Γ J) (ν : Measure G) (g : G) :
    IsFundamentalDomain Γ ((· * g) ⁻¹' (J : Set G)) ν := by
  apply IsFundamentalDomain.mk'
    (h.2.1.measurableSet.preimage (measurable_mul_const g)).nullMeasurableSet
  intro x
  obtain ⟨γ, hγ, hu⟩ := h.2.2 (x * g)
  refine ⟨γ⁻¹, ?_, fun δ hδ => ?_⟩
  · change γ.val⁻¹ * x * g ∈ J
    rwa [mul_assoc]
  · change δ.val * x * g ∈ J at hδ
    have he : δ⁻¹ = γ := hu δ⁻¹ (by simpa [mul_assoc] using hδ)
    simpa using congrArg Inv.inv he

private theorem rightInvariant [LocallyCompactSpace G] (h : ExactDomain Γ J) :
    (Measure.haarMeasure h.positiveCompact).IsMulRightInvariant := by
  have := h.countable
  let ν := Measure.haarMeasure h.positiveCompact
  have hJ : IsFundamentalDomain Γ (J : Set G) ν := by simpa using h.leftDomain ν 1
  refine ⟨fun g => Eq.symm ((Measure.haarMeasure_eq_iff h.positiveCompact (ν.map (· * g))).mpr ?_)⟩
  change (ν.map (· * g)) (J : Set G) = 1
  rw [Measure.map_apply (measurable_mul_const g) h.2.1.measurableSet,
    (h.leftDomain ν g).measure_eq hJ]
  exact Measure.haarMeasure_self (K₀ := h.positiveCompact)

/-- Push forward the restriction to a right Γ-domain. The saturated lift
of a Borel set has equal measure inside every such domain. -/
private theorem quotientProbability (h : ExactDomain Γ J) (ν : Measure G)
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (hn : ν (J : Set G) = 1) :
    letI : MeasurableSpace (G ⧸ Γ) := borel (G ⧸ Γ)
    ∃ μ : Measure (G ⧸ Γ), IsProbabilityMeasure μ ∧ SMulInvariantMeasure G (G ⧸ Γ) μ := by
  let : MeasurableSpace (G ⧸ Γ) := borel (G ⧸ Γ)
  have : BorelSpace (G ⧸ Γ) := ⟨rfl⟩
  have := h.countable
  have hd (g : G) : IsFundamentalDomain Γ.op ((g * ·) ⁻¹' (J : Set G)) ν := by
    apply IsFundamentalDomain.mk'
      (h.2.1.measurableSet.preimage (measurable_const_mul g)).nullMeasurableSet
    intro x
    apply Γ.equivOp.existsUnique_congr_right.mp
    change ∃! γ : Γ, g * (x * γ.val) ∈ J
    simpa only [mul_assoc] using h.rightUnique (g * x)
  have hJ : IsFundamentalDomain Γ.op (J : Set G) ν := by simpa using hd 1
  let π : G → G ⧸ Γ := QuotientGroup.mk
  have hm : Measurable π := QuotientGroup.continuous_mk.measurable
  refine ⟨(ν.restrict J).map π, ⟨?_⟩, ⟨?_⟩⟩
  · rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, hn]
  · intro g A hA
    have ht : MeasurableSet ((g • ·) ⁻¹' A) := hA.preimage (continuous_const_smul g).measurable
    rw [Measure.map_apply hm ht, Measure.map_apply hm hA,
      Measure.restrict_apply (hm ht), Measure.restrict_apply (hm hA)]
    have hs (γ : Γ.op) : (γ • ·) ⁻¹' (π ⁻¹' A) = π ⁻¹' A := by
      ext x
      change π (x * γ.val.unop) ∈ A ↔ π x ∈ A
      rw [show π (x * γ.val.unop) = π x from QuotientGroup.mk_mul_of_mem x γ.property]
    rw [← (hd g⁻¹).measure_set_eq hJ (hm hA) hs,
      ← measure_preimage_mul ν g ((π ⁻¹' A) ∩ (g⁻¹ * ·) ⁻¹' (J : Set G)), preimage_inter]
    have hp : (g * ·) ⁻¹' ((g⁻¹ * ·) ⁻¹' (J : Set G)) = J := by
      ext x
      simp
    rw [hp]
    rfl

end Measure

theorem isUniformLattice [T2Space G] [LocallyCompactSpace G] (h : ExactDomain Γ J) :
    IsUniformLattice Γ := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have := h.rightInvariant
  exact ⟨h.discreteTopology, h.compactSpace,
    h.quotientProbability (Measure.haarMeasure h.positiveCompact) Measure.haarMeasure_self⟩

end ExactDomain
end K2046
