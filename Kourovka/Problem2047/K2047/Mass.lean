import K2047.Borel

noncomputable section
open Set MeasureTheory
namespace K2047

private lemma act_mul (ρ : Act) (g h : G) (x : X) :
    ρ (g * h) x = ρ g (ρ h x) := by
  rw [map_mul]
  rfl

private lemma act_cancel (ρ : Act) (g : G) (x : X) :
    ρ g (ρ g⁻¹ x) = x := by
  rw [← act_mul, mul_inv_cancel, map_one]
  rfl

private lemma line_open : IsOpen L := isOpenMap_inl.isOpen_range
private lemma bits_open : IsOpen B := isOpenMap_inr.isOpen_range

private lemma line_bits_disjoint : Disjoint L B := by
  apply disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨y, h⟩
  cases h

private lemma line_or_bit (x : X) : x ∈ L ∨ x ∈ C false ∨ x ∈ C true := by
  rcases x with a | b
  · exact .inl ⟨a, rfl⟩
  · right
    cases e : b 0 with
    | false => exact .inl ⟨b, e, rfl⟩
    | true  => exact .inr ⟨b, e, rfl⟩

/-- By using an inverse prefix map, make the mass returning through the zero
cylinder arbitrarily small, without altering the current mass of the line. -/
private lemma clear_zero (ρ : Act) (hs : squeeze ρ)
    (small_open : ∀ (μ : ProbabilityMeasure X) (ε : ℝ), 0 < ε →
      ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ W ⊆ B ∧ (μ : Measure X).real W < ε)
    (μ : ProbabilityMeasure X) (g : G) (δ : ℝ) (hδ : 0 < δ) :
    ∃ j : G, (μ : Measure X).real (ρ j ⁻¹' L) = (μ : Measure X).real (ρ g ⁻¹' L) ∧
      (μ : Measure X).real (ρ j ⁻¹' C false) < δ := by
  obtain ⟨W, ho, hn, hb, hw⟩ := small_open (μ.map (ρ g)) δ hδ
  have hw' : (μ : Measure X).real (ρ g ⁻¹' W) < δ := by
    simpa only [Measure.real, μ.map_apply' (ρ g).continuous.measurable.aemeasurable
      ho.measurableSet] using hw
  obtain ⟨p, hp, hpW⟩ := hs W ho hn hb false
  refine ⟨p⁻¹ * g, ?_, ?_⟩
  · have he : ρ (p⁻¹ * g) ⁻¹' L = ρ g ⁻¹' L := by
      ext x
      change ρ (p⁻¹ * g) x ∈ L ↔ ρ g x ∈ L
      rw [act_mul]
      have hpres (y : X) : ρ p y ∈ L ↔ y ∈ L := Set.ext_iff.mp hp y
      rw [← hpres (ρ p⁻¹ (ρ g x)), act_cancel]
    rw [he]
  · refine lt_of_le_of_lt (measureReal_mono ?_) hw'
    intro x hx
    have hx' := hpW hx
    change ρ p (ρ (p⁻¹ * g) x) ∈ W at hx'
    rw [act_mul, act_cancel] at hx'
    exact hx'

/-- The escaping sets cover the current line. The transfer with largest
escaping mass loses at least one third, offset only by the zero cylinder. -/
private lemma transfer_step (ρ : Act) (q : Fin 3 → G)
    (hsub : ∀ i, ρ (q i) ⁻¹' L ⊆ L ∪ C false)
    (hcov : ∀ x ∈ L, ∃ i, ρ (q i) x ∈ B)
    (μ : ProbabilityMeasure X) (g : G) :
    ∃ k : G, (μ : Measure X).real (ρ k ⁻¹' L) +
      (μ : Measure X).real (ρ g ⁻¹' L) / 3 ≤
      (μ : Measure X).real (ρ g ⁻¹' L) + (μ : Measure X).real (ρ g ⁻¹' C false) := by
  let E (i : Fin 3) := (ρ g ⁻¹' L) ∩ (ρ (q i * g) ⁻¹' B)
  have hc : ρ g ⁻¹' L ⊆ ⋃ i, E i := by
    intro x hx
    obtain ⟨i, hi⟩ := hcov (ρ g x) hx
    refine mem_iUnion.mpr ⟨i, hx, ?_⟩
    change ρ (q i * g) x ∈ B
    rw [act_mul]
    exact hi
  have hsum : (μ : Measure X).real (ρ g ⁻¹' L) ≤
      ∑ i, (μ : Measure X).real (E i) :=
    (measureReal_mono hc).trans (measureReal_iUnion_fintype_le E)
  obtain ⟨i, hi⟩ : ∃ i, (μ : Measure X).real (ρ g ⁻¹' L) / 3 ≤
      (μ : Measure X).real (E i) := by
    by_contra! h
    rw [Fin.sum_univ_three] at hsum
    linarith only [hsum, h 0, h 1, h 2]
  refine ⟨q i * g, ?_⟩
  have hd : Disjoint (E i) (ρ (q i * g) ⁻¹' L) := by
    exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp line_bits_disjoint hy hx.2
  have hc' : E i ∪ (ρ (q i * g) ⁻¹' L) ⊆ (ρ g ⁻¹' L) ∪ (ρ g ⁻¹' C false) := by
    rintro x (hx | hx)
    · exact .inl hx.1
    · change ρ (q i * g) x ∈ L at hx
      rw [act_mul] at hx
      exact hsub i (show ρ g x ∈ ρ (q i) ⁻¹' L from hx)
  have hm : (μ : Measure X).real (E i ∪ (ρ (q i * g) ⁻¹' L)) ≤
      (μ : Measure X).real (ρ g ⁻¹' L) + (μ : Measure X).real (ρ g ⁻¹' C false) :=
    (measureReal_mono hc').trans (measureReal_union_le _ _)
  rw [measureReal_union hd
    (line_open.preimage (ρ (q i * g)).continuous).measurableSet] at hm
  linarith only [hm, hi]

/-- Near the infimum a transfer cannot improve the mass much, so the
line already has mass below the prescribed positive tolerance. -/
private lemma clear_line (ρ : Act) (hs : squeeze ρ) (q : Fin 3 → G)
    (hsub : ∀ i, ρ (q i) ⁻¹' L ⊆ L ∪ C false)
    (hcov : ∀ x ∈ L, ∃ i, ρ (q i) x ∈ B)
    (small_open : ∀ (μ : ProbabilityMeasure X) (ε : ℝ), 0 < ε →
      ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ W ⊆ B ∧ (μ : Measure X).real W < ε)
    (μ : ProbabilityMeasure X) (δ : ℝ) (hδ : 0 < δ) :
    ∃ g : G, (μ : Measure X).real (ρ g ⁻¹' L) < δ := by
  let m (g : G) := (μ : Measure X).real (ρ g ⁻¹' L)
  have mb : BddBelow (range m) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨g, rfl⟩
    exact measureReal_nonneg
  obtain ⟨g, hg⟩ := exists_lt_of_ciInf_lt
    (show (⨅ i, m i) < (⨅ i, m i) + δ / 10 from lt_add_of_pos_right _ (by positivity))
  obtain ⟨j, hje, hj⟩ := clear_zero ρ hs small_open μ g (δ / 10) (by positivity)
  obtain ⟨k, hk⟩ := transfer_step ρ q hsub hcov μ j
  have hkl := ciInf_le mb k
  change m g < (⨅ i, m i) + δ / 10 at hg
  change m j = m g at hje
  change m k + m j / 3 ≤ m j + (μ : Measure X).real (ρ j ⁻¹' C false) at hk
  exact ⟨j, show m j < δ by linarith only [hδ, hg, hj, hje, hk, hkl]⟩

/-- After clearing the line, clear the zero cylinder once more to concentrate
on the cylinder of sequences starting with one. -/
private lemma mostly_one (ρ : Act) (hs : squeeze ρ) (q : Fin 3 → G)
    (hsub : ∀ i, ρ (q i) ⁻¹' L ⊆ L ∪ C false)
    (hcov : ∀ x ∈ L, ∃ i, ρ (q i) x ∈ B)
    (small_open : ∀ (μ : ProbabilityMeasure X) (ε : ℝ), 0 < ε →
      ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ W ⊆ B ∧ (μ : Measure X).real W < ε)
    (μ : ProbabilityMeasure X) (ε : ℝ) (he : 0 < ε) :
    ∃ j : G, 1 - ε < (μ : Measure X).real (ρ j ⁻¹' C true) := by
  obtain ⟨g, hg⟩ := clear_line ρ hs q hsub hcov small_open μ (ε / 2) (half_pos he)
  obtain ⟨j, hje, hj⟩ := clear_zero ρ hs small_open μ g (ε / 2) (half_pos he)
  have hcov' : (univ : Set X) ⊆
      (ρ j ⁻¹' L) ∪ ((ρ j ⁻¹' C false) ∪ (ρ j ⁻¹' C true)) :=
    fun x _ => line_or_bit (ρ j x)
  have hm := (measureReal_mono (μ := (μ : Measure X)) hcov').trans
    (measureReal_union_le _ _)
  rw [probReal_univ] at hm
  have hu := measureReal_union_le (μ := (μ : Measure X)) (ρ j ⁻¹' C false) (ρ j ⁻¹' C true)
  exact ⟨j, by linarith only [hm, hu, hg, hj, hje]⟩

/-- Any nonempty open set can receive the cylinder of sequences starting with one. -/
private lemma aim_one (ρ : Act) (hs : squeeze ρ) (q : Fin 3 → G)
    (hcov : ∀ x ∈ L, ∃ i, ρ (q i) x ∈ B)
    (U : Set X) (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ p : G, MapsTo (ρ p) (C true) U := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨g, hg⟩ : ∃ g : G, ρ g x ∈ B := by
    rcases x with a | b
    · obtain ⟨i, hi⟩ := hcov (.inl a) ⟨a, rfl⟩
      exact ⟨q i, hi⟩
    · refine ⟨1, ?_⟩
      rw [map_one]
      exact ⟨b, rfl⟩
  obtain ⟨p, _, hp⟩ := hs (B ∩ ρ g⁻¹ ⁻¹' U)
    (bits_open.inter (ho.preimage (ρ g⁻¹).continuous))
    ⟨ρ g x, hg, by
      change ρ g⁻¹ (ρ g x) ∈ U
      rw [← act_mul, inv_mul_cancel, map_one]
      exact hx⟩ inter_subset_left true
  refine ⟨g⁻¹ * p, ?_⟩
  intro y hy
  rw [act_mul]
  exact (hp hy).2

/-- Concentrate an arbitrary probability measure in an arbitrary nonempty open set. -/
theorem mass (f : Gen) (hs : squeeze (FreeGroup.lift f)) (ht : transfers f)
    (small_open : ∀ (μ : ProbabilityMeasure X) (ε : ℝ), 0 < ε →
      ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ W ⊆ B ∧ (μ : Measure X).real W < ε) :
    concentrates (FreeGroup.lift f) := by
  let ρ : Act := FreeGroup.lift f
  let q (i : Fin 3) : G := FreeGroup.of (.inr i)
  have hsub : ∀ i, ρ (q i) ⁻¹' L ⊆ L ∪ C false := by
    simpa only [ρ, q, FreeGroup.lift_apply_of] using ht.1
  have hcov : ∀ x ∈ L, ∃ i, ρ (q i) x ∈ B := by
    simpa only [ρ, q, FreeGroup.lift_apply_of] using ht.2.1
  intro μ U ho hn ε he
  obtain ⟨j, hj⟩ := mostly_one ρ hs q hsub hcov small_open μ ε he
  obtain ⟨p, hp⟩ := aim_one ρ hs q hcov U ho hn
  refine ⟨p * j, lt_of_lt_of_le hj (measureReal_mono ?_)⟩
  intro x hx
  change ρ (p * j) x ∈ U
  rw [act_mul]
  exact hp hx

end K2047
