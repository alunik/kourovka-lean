import K1618.ShiftDerived
import K1618.ShiftSpec

/-! Lifting the deep vector from the auxiliary group. -/

noncomputable section
namespace K1618.Shift
open SemidirectProduct
open scoped commutatorElement

variable {Q A B W G : Type} [Group Q] [AddCommGroup A] [AddCommGroup B]
  [Group W] [LinearOrder W] [Group G] {S : Stage Q A} {E : Step S B}
  (L : ShiftSpec E W) (f : G →* Ambient L.δ) {h t' : G}

/-- The commutators of the shift powers with h lift the letters of Q. -/
theorem layer_top (gen : S.Generates)
    (fh : f h = inl (L.v E.v)) (ft : f t' = t L.δ) :
    (layer f inl 0).map L.q = ⊤ := by
  apply top_unique
  rw [← show Subgroup.closure (Set.range S.letter) = ⊤ from gen]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i, rfl⟩
  refine Subgroup.mem_map.mpr ⟨(L.δ ^ (i+1)) (L.v E.v) * (L.v E.v)⁻¹, ?_, ?_⟩
  · apply Subgroup.mem_comap.mpr
    refine Subgroup.mem_map.mpr ⟨⁅t' ^ (i+1), h⁆, ?_, ?_⟩
    · rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_zero]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    · rw [map_commutatorElement, map_pow, fh, ft, commutatorElement_def, t_pow_conj,
        map_mul, map_inv]
  · rw [map_mul, map_inv, L.q_v, L.q_shift, inv_one, mul_one]

theorem lift_deep {m : ℕ} {D : Signed S} (U : Deep D m) (gen : S.Generates)
    (hm : 1 ≤ m) (fh : f h = inl (L.v E.v)) (ft : f t' = t L.δ) :
    ∃ (T : G) (w : W), T ∈ Subgroup.derivedSeries G m ∧ f T = inl w ∧ L.q w = S.base U.a := by
  have mem := lower_image f inl L.q (layer_top L f gen fh ft) (m - 1) U.mem
  obtain ⟨w, hw, hq⟩ := Subgroup.mem_map.mp mem
  obtain ⟨T, hT, he⟩ := Subgroup.mem_map.mp (Subgroup.mem_comap.mp hw)
  rw [Nat.sub_add_cancel hm] at hT
  exact ⟨T, w, hT, he, hq⟩

end K1618.Shift
