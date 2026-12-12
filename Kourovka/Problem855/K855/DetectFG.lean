import K855.DetectBase

noncomputable section
namespace K855.RestrictedWreath
universe u
open scoped Classical
variable {X T : Type u} [Group X] [Group T]

theorem shift_bulb (t p : T) (x : X) :
    top X T t * bulb p x * (top X T t)⁻¹ = bulb (t * p) x := by
  apply Subtype.ext
  ext s
  · simp [inv_mul_eq_iff_eq_mul]
  · simp

/-- A subgroup containing all top elements and the one lamp at the identity is full. -/
theorem generated (H : Subgroup ↥(RestrictedWreath X T))
    (ht : ∀ t : T, top X T t ∈ H) (hb : ∀ x : X, bulb (1 : T) x ∈ H) :
    H = ⊤ := by
  have hall (t : T) (x : X) : bulb t x ∈ H := by
    simpa only [shift_bulb, mul_one] using H.mul_mem (H.mul_mem (ht t) (hb x)) (H.inv_mem (ht t))
  have aux (s : Finset T) (w : ↥(RestrictedWreath X T))
      (hw : ∀ t, t ∉ s → w.val.left t = 1) : w ∈ H := by
    induction s using Finset.induction_on generalizing w with
    | empty =>
      have e : w = top X T w.val.right := by
        apply Subtype.ext
        ext t
        · simpa using hw t (by simp)
        · rfl
      exact e.symm ▸ ht _
    | @insert t s h ih =>
      let b := bulb t (w.val.left t)
      have hb' : b ∈ H := hall _ _
      have hy : b⁻¹ * w ∈ H := by
        apply ih
        intro q hq
        by_cases e : q = t
        · simp [b, e]
        · simp [b, e, hw q (by simp [e, hq])]
      simpa using H.mul_mem hb' hy
  apply top_unique
  intro w _
  have hw := mem_restrictedWreath.mp w.property
  exact aux hw.toFinset w fun t ht => by
    by_contra e
    exact ht (hw.mem_toFinset.mpr e)

instance fg [Group.FG X] [Group.FG T] : Group.FG ↥(RestrictedWreath X T) := by
  let R := (top X T).range
  let L := (bulb (1 : T) : X →* ↥(RestrictedWreath X T)).range
  have hR : R.FG := by unfold R; infer_instance
  have hL : L.FG := by unfold L; infer_instance
  have e : R ⊔ L = ⊤ := by
    apply generated
    · intro t
      exact (show R ≤ R ⊔ L from le_sup_left) (show top X T t ∈ R from ⟨t, rfl⟩)
    · intro x
      exact (show L ≤ R ⊔ L from le_sup_right) (show bulb (1 : T) x ∈ L from ⟨x, rfl⟩)
  exact Group.fg_def.mpr (e ▸ hR.sup hL)

end K855.RestrictedWreath
