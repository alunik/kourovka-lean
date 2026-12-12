import K2046.Restricted
import K2046.Averages

/-! Averaging for the stabilizer of a constant tuple. -/

noncomputable section
namespace K2046

variable (I : Type) {L : Type} [Group L] [TopologicalSpace L] (K : Subgroup L)
    (H : Type) [Group H] [MulAction H I] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [CompactSpace H]

theorem rpBand_averages (P : Subgroup L) (hp : Averages P) : Averages (rpBand I K P) :=
  Averages.dense_family (fun i => P.map (rpSlot I K i))
    (fun i => hp.map (φ := rpSlot I K i) (continuous_rpSlot I K i))
    (rpSlot_le I K P) (rpSlot_comm I K P) (rpSlot_dense I K P)

theorem rhStabilizer_averages {Y : Type} [MulAction L Y] (y : Y)
    (hp : Averages (MulAction.stabilizer L y)) :
    Averages (MulAction.stabilizer (RH I K H) (fun _ : I => y)) := by
  let P := rpBand I K (MulAction.stabilizer L y)
  let l : RP I K →* RH I K H := SemidirectProduct.inl
  let r : H →* RH I K H := SemidirectProduct.inr
  have hl : Continuous l := sd_continuous_mk (reindex I K H) continuous_id continuous_const
  have hr : Continuous r := sd_continuous_mk (reindex I K H) continuous_const continuous_id
  have hP : Averages (P.map l) := Averages.map (φ := l) (rpBand_averages I K _ hp) hl
  have hH : Averages (⊤ : Subgroup H) := Averages.compact isCompact_univ
  intro B _ _ φ hφ Z _ _ _ _ _ S hn μ hμ
  refine Averages.pair (H := MulAction.stabilizer (RH I K H) (fun _ : I => y))
    hP (hH.map (φ := r) hr) ?_ ?_ ?_ ?_ φ hφ S hn μ hμ
  · rintro _ ⟨a, ha, rfl⟩
    apply MulAction.mem_stabilizer_iff.mpr
    funext i
    exact MulAction.mem_stabilizer_iff.mp (ha i)
  · rintro _ ⟨h, _, rfl⟩
    apply MulAction.mem_stabilizer_iff.mpr
    funext i
    exact one_smul L y
  · rintro _ ⟨h, _, rfl⟩ _ ⟨a, ha, rfl⟩
    refine ⟨reindex I K H h⁻¹ a, fun i => ha ((h⁻¹)⁻¹ • i), ?_⟩
    rw [← map_inv]
    simpa only [inv_inv] using
      (SemidirectProduct.inl_aut (φ := reindex I K H) h⁻¹ a)
  · intro g hg
    refine ⟨l g.left, ⟨g.left, ?_, rfl⟩, r g.right, ⟨g.right, trivial, rfl⟩,
      SemidirectProduct.inl_left_mul_inr_right g⟩
    intro i
    exact MulAction.mem_stabilizer_iff.mpr
      (congrFun (MulAction.mem_stabilizer_iff.mp hg) i)

end K2046
