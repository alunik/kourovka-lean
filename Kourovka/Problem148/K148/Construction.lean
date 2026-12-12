import K148.Basic

/-! Finite separation of short ray moves and the compactly supported extension. -/
noncomputable section
namespace K148

open FreeGroup

private theorem finiteBall (n : ℕ) : { w : F | norm w < n }.Finite := by
  apply Set.Finite.of_finite_image (f := fun w : F => w.toWord) _ toWord_injective.injOn
  apply (List.finite_length_le (Bool × Bool) n).subset
  rintro _ ⟨w, hw, rfl⟩
  exact Nat.le_of_lt hw

private def ball (n : ℕ) := (finiteBall n).toFinset

private theorem in_ball (n : ℕ) (w : F) : w ∈ ball n ↔ norm w < n :=
  (finiteBall n).mem_toFinset

private theorem one_ball {n : ℕ} (hn : 0 < n) : (1 : F) ∈ ball n :=
  (in_ball n 1).mpr (by simpa using hn)

private def joint (b : ℝ ≃o ℝ) (d : ℕ) (w : F) : Space d ≃ₜ Space d :=
  (Homeomorph.piCongrRight (Y₁ := fun _ : Fin d => ℝ) (Y₂ := fun _ => ℝ)
    (fun _ => (line b w).toHomeomorph)).prodCongr
    ⟨lattice w, continuous_of_discreteTopology, continuous_of_discreteTopology⟩

private theorem joint_mul (b : ℝ ≃o ℝ) {d : ℕ} (u v : F) (y : Space d) :
    joint b d (u * v) y = joint b d u (joint b d v y) := by
  change ((fun i => line b (u * v) (y.1 i)), lattice (u * v) y.2) =
    ((fun i => line b u (line b v (y.1 i))), lattice u (lattice v y.2))
  rw [_root_.map_mul, _root_.map_mul]
  rfl

private theorem joint_one (b : ℝ ≃o ℝ) {d : ℕ} (y : Space d) :
    joint b d 1 y = y := by
  change ((fun i => line b 1 (y.1 i)), lattice 1 y.2) = y
  rw [_root_.map_one, _root_.map_one]
  rfl

/-- Allocate one coordinate to each possible obstruction, with a spare at identity. -/
private theorem coordinates (b : ℝ ≃o ℝ) (a : ℝ) (n : ℕ) (hn : 0 < n)
    (hm : Moves b a n) :
    ∃ d : ℕ, 0 < d ∧ ∃ q : X d, (∀ i, a < q i) ∧
      ∀ w ∈ ball n, w ≠ 1 → (fun i => line b w (q i)) ≠ q := by
  classical
  let S := ↥(ball n)
  have : Nonempty S := ⟨⟨1, one_ball hn⟩⟩
  have hx : ∀ w : S, ∃ t : ℝ, a < t ∧ (w.val ≠ 1 → line b w.val t ≠ t) := by
    intro w
    by_cases hw : w.val = 1
    · exact ⟨a+1, by linarith, fun ne => (ne hw).elim⟩
    obtain ⟨t, ht, ht'⟩ := hm w.val hw ((in_ball n _).mp w.property)
    exact ⟨t, ht, fun _ => ht'⟩
  choose t ht hmove using hx
  let e := Fintype.equivFin S
  refine ⟨Fintype.card S, Fintype.card_pos, fun i => t (e.symm i), fun i => ht _, ?_⟩
  intro w hw hw' he
  have h := congrFun he (e ⟨w, hw⟩)
  simp only [Equiv.symm_apply_apply] at h
  exact hmove ⟨w, hw⟩ hw' h

private theorem bump (b : ℝ ≃o ℝ) {n d : ℕ} (q : X d)
    (hm : ∀ w ∈ ball n, w ≠ 1 → (fun i => line b w (q i)) ≠ q) :
    ∃ H : Space d → ℝ, Continuous H ∧ HasCompactSupport H ∧
      (∀ y, H y ≤ n) ∧
      (∀ z, H (q, z) = if z = p then (n : ℝ) else 0) ∧
      (∀ w ∈ ball n, w ≠ 1 → ∀ z, H (joint b d w (q,z)) = 0) := by
  classical
  let A : Set (X d) := (fun w : F => fun i => line b w (q i)) ''
    {w | w ∈ ball n ∧ w ≠ 1}
  have hA : A.Finite := ((ball n).finite_toSet.subset (by
    intro w hw
    exact hw.1) : Set.Finite {w | w ∈ ball n ∧ w ≠ 1}).image _
  have hq : q ∉ A := by
    rintro ⟨w, ⟨hw, hne⟩, he⟩
    exact hm w hw hne he
  let B : Set (Space d) := Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' {z : Z | z ≠ p}
  have hB : IsClosed B := (hA.isClosed.preimage continuous_fst).union
    ((isClopen_discrete _).isClosed.preimage continuous_snd)
  have hdis : Disjoint {(q,p)} B := by
    rw [Set.disjoint_singleton_left]
    simp [B, hq]
  obtain ⟨h, h1, h0, hc, hr⟩ :=
    exists_continuous_one_zero_of_isCompact isCompact_singleton hB hdis
  refine ⟨fun y => (n : ℝ) * h y, continuous_const.mul h.continuous, ?_, ?_, ?_, ?_⟩
  · exact HasCompactSupport.mul_left (f := fun _ => (n : ℝ)) hc
  · intro y
    exact mul_le_of_le_one_right (by positivity) (hr y).2
  · intro z
    by_cases hz : z = p
    · subst z
      have hq1 : h (q,p) = 1 := h1 (Set.mem_singleton _)
      simp [hq1]
    · have hz0 : h (q,z) = 0 := h0 (Or.inr hz)
      simp [hz0, hz]
  · intro w hw hne z
    have hw0 : h (joint b d w (q,z)) = 0 := h0 (Or.inl ⟨w, ⟨hw, hne⟩, rfl⟩)
    simp only [hw0, mul_zero]

/-- The finite upper envelope. The cost of a step is exactly one. -/
private def envelope (b : ℝ ≃o ℝ) {n d : ℕ} (hn : 0 < n)
    (H : Space d → ℝ) (y : Space d) : ℝ :=
  max 0 ((ball n).sup' ⟨1, one_ball hn⟩
    (fun w => H (joint b d w y) - (norm w : ℝ)))

private theorem envelope_continuous (b : ℝ ≃o ℝ) {n d : ℕ} (hn : 0 < n)
    {H : Space d → ℝ} (hc : Continuous H) : Continuous (envelope b hn H) := by
  exact continuous_const.max (Continuous.finset_sup'_apply
    (f := fun w y => H (joint b d w y) - (norm w : ℝ))
    ⟨1, one_ball hn⟩ (fun w _ => (hc.comp (joint b d w).continuous).sub continuous_const))

private theorem envelope_compact (b : ℝ ≃o ℝ) {n d : ℕ} (hn : 0 < n)
    {H : Space d → ℝ} (hc : HasCompactSupport H) :
    HasCompactSupport (envelope b hn H) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((ball n).isCompact_biUnion (f := fun w => tsupport (H ∘ joint b d w))
      (fun w _ => (hc.comp_homeomorph _).isCompact))
  intro y hy
  obtain ⟨w, hw, he⟩ := Finset.exists_mem_eq_sup' (s := ball n) ⟨1, one_ball hn⟩
    (fun w => H (joint b d w y) - (norm w : ℝ))
  refine Set.mem_iUnion₂.mpr ⟨w, hw, subset_tsupport _ ?_⟩
  change H (joint b d w y) ≠ 0
  intro hz
  apply hy
  unfold envelope
  rw [he, hz]
  exact max_eq_left (by simp)

private theorem term_le (b : ℝ ≃o ℝ) {n d : ℕ} (hn : 0 < n)
    {H : Space d → ℝ} (hb : ∀ y, H y ≤ n) (w : F) (y : Space d) :
    H (joint b d w y) - (norm w : ℝ) ≤ envelope b hn H y := by
  by_cases hw : norm w < n
  · exact le_max_of_le_right (Finset.le_sup'
      (fun g => H (joint b d g y) - (norm g : ℝ)) ((in_ball n _).mpr hw))
  · have hl : (n : ℝ) ≤ norm w := by exact_mod_cast le_of_not_gt hw
    exact le_max_of_le_left (sub_nonpos.mpr ((hb _).trans hl))

private theorem step_le (b : ℝ ≃o ℝ) {n d : ℕ} (hn : 0 < n)
    {H : Space d → ℝ} (hb : ∀ y, H y ≤ n) (s : F) (hs : norm s = 1) (y : Space d) :
    envelope b hn H (joint b d s y) ≤ envelope b hn H y + 1 := by
  refine max_le (add_nonneg (le_max_left _ _) zero_le_one) ?_
  apply Finset.sup'_le
  intro w _
  have h := term_le b hn hb (w * s) y
  rw [joint_mul] at h
  have hl : (norm (w * s) : ℝ) ≤ (norm w : ℝ) + 1 := by
    exact_mod_cast (show norm (w * s) ≤ norm w + 1 by
      simpa only [hs] using norm_mul_le w s)
  linarith

private theorem step_abs (b : ℝ ≃o ℝ) {n d : ℕ} (hn : 0 < n)
    {H : Space d → ℝ} (hb : ∀ y, H y ≤ n) (s : F) (hs : norm s = 1) (y : Space d) :
    |envelope b hn H (joint b d s y) - envelope b hn H y| ≤ 1 := by
  have h := step_le b hn hb s⁻¹ (by rw [norm_inv_eq, hs]) (joint b d s y)
  rw [← joint_mul, inv_mul_cancel, joint_one] at h
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (step_le b hn hb s hs y),
    sub_le_iff_le_add'.mpr h⟩

theorem moves_test (b : ℝ ≃o ℝ) (a : ℝ) (n : ℕ) (hn : 0 < n) (hm : Moves b a n) :
    Test b a n := by
  obtain ⟨d, hd, q, hq, hsep⟩ := coordinates b a n hn hm
  obtain ⟨H, hc, hk, hb, hp, hz⟩ := bump b q hsep
  refine ⟨d, hd, q, hq, envelope b hn H, envelope_continuous b hn hc,
      envelope_compact b hn hk, ?_, ?_, ?_⟩
  · intro z
    have hpos : 0 ≤ H (q,z) := by rw [hp]; split <;> positivity
    rw [← hp]
    apply le_antisymm
    · refine max_le hpos ?_
      apply Finset.sup'_le
      intro w hw
      by_cases h : w = 1
      · simp only [h, joint_one, FreeGroup.norm_one, Nat.cast_zero, sub_zero, le_refl]
      · rw [hz w hw h z]
        exact le_trans (by simp : (0 : ℝ) - ↑(norm w) ≤ 0) hpos
    · simpa only [joint_one, FreeGroup.norm_one, Nat.cast_zero, sub_zero] using term_le b hn hb 1 (q,z)
  · intro x z
    have h := step_abs b hn hb (FreeGroup.of false) (norm_of _) (x,z)
    change |envelope b hn H ((fun i => line b (FreeGroup.of false) (x i)),
      lattice (FreeGroup.of false) z) - _| ≤ 1 at h
    simp only [line, lattice, lift_apply_of, Bool.false_eq_true, ↓reduceIte] at h
    exact h
  · intro x z
    have h := step_abs b hn hb (FreeGroup.of true) (norm_of _) (x,z)
    change |envelope b hn H ((fun i => line b (FreeGroup.of true) (x i)),
      lattice (FreeGroup.of true) z) - _| ≤ 1 at h
    simp only [line, lattice, lift_apply_of, ↓reduceIte] at h
    exact h

end K148
