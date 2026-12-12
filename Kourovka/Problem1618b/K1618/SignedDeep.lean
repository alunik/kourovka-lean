import K1618.SignedVec
import K1618.Stage

/-! A lift in the previous derived series acts, after two shifts, as a pure translation.
Iterating its commutator with the new seed realizes the required finite difference. -/
noncomputable section
namespace K1618.Signed

variable {Q R : Type} [Group Q] [Group R]

theorem diffVec_mem (P : Stage R (Q →₀ ℤ)) {m : ℕ} {y : Q} {z : R}
    (hz : z ∈ Subgroup.derivedSeries R (m-1))
    (hact : ∀ b, P.act z b = translate y b) (j : ℕ) (hj : j ≤ m) :
    P.base (diffVec y j) ∈ Subgroup.derivedSeries R j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hu : P.up z ∈ Subgroup.derivedSeries R j :=
      Subgroup.map_derivedSeries_le_derivedSeries P.up j
        ⟨z, Subgroup.derivedSeries_antitone R (show j ≤ m-1 by omega) hz, rfl⟩
    rw [diffVec, ← hact, sub_eq_add_neg, P.base_add, P.base_neg, ← P.up_base_conj]
    exact Subgroup.commutator_mem_commutator hu (ih (by omega))

theorem deep [LinearOrder Q] [MulLeftMono Q]
    {P : Stage R (Q →₀ ℤ)} (E : Signed P)
    (haug : E.aug = mass Q) (hs : P.seed = Finsupp.single 1 1)
    (π : R →* Q) (hπ : Function.Surjective π)
    (hact : ∀ r b, P.act (P.up r) b = translate (π r) b)
    (m : ℕ) (hm : 2 ≤ m) (hl : Subgroup.derivedSeries Q (m-1) ≠ ⊥) :
    Nonempty (Deep E (m+1)) := by
  obtain ⟨y, hy⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hl
  have hne : y.val ≠ 1 := fun e => hy (Subtype.ext e)
  have hp (j : ℕ) (hj : 0 < j) : y.val ^ j ≠ 1 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact (pow_lt_one' h hj.ne').ne
    · exact (one_lt_pow' h hj.ne').ne'
  obtain ⟨r, hr, hyr⟩ := Subgroup.derivedSeries_le_map_derivedSeries hπ (m-1) y.property
  have hz : P.up r ∈ Subgroup.derivedSeries R (m-1) :=
    Subgroup.map_derivedSeries_le_derivedSeries P.up (m-1) ⟨r, hr, rfl⟩
  have htr (b) : P.act (P.up r) b = translate y.val b := by rw [hact, hyr]
  refine ⟨⟨Finsupp.applyAddHom (y.val ^ m), diffVec y.val m, (diffVec_coeff hp m).1,
      ?_, ?_, ?_⟩⟩
  · rw [hs]
    exact Finsupp.single_eq_of_ne (hp m (by omega))
  · rw [haug]
    obtain _ | m := m
    · omega
    exact mass_diffVec _ _
  · exact diffVec_mem P hz htr m le_rfl

end K1618.Signed
