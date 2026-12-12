import K55.ArrayOperator

/-! The two possible reductions of a family of arrays along an invariant subspace. -/

noncomputable section
namespace K55.ArrayData

variable {K : Type} [Field K] {R : Subring K} {α β : K ≃+* K}
  {m : ℕ} {q : K} {c e : ℕ → K} {A B : Set ℕ}
  {V : Type} [AddCommGroup V] [Module K V]
  (D : ArrayData R α β m q c e A V)
  {U : Submodule K V} (hp : ∀ x ∈ U, D.P x ∈ U) (hq : ∀ x ∈ U, D.Q x ∈ U)
  (hb : B ⊆ A)

private def subArray (hw : ∀ n ∈ B, ∀ h, D.w n h ∈ U) (n : ℕ) (h : H) : U := by
  classical
  exact if hn : n ∈ B then ⟨D.w n h, hw n hn h⟩ else 0

private lemma subArray_val (hw : ∀ n ∈ B, ∀ h, D.w n h ∈ U) {n : ℕ} (hn : n ∈ B) (h : H) :
    (D.subArray hw n h).val = D.w n h := by
  simp [subArray, hn]

variable [FiniteDimensional K V]

/-- If the chosen arrays are contained in the invariant subspace, restrict to that space. -/
def restriction [IsNoetherianRing R] [IsFractionRing R K]
    (hw : ∀ n ∈ B, ∀ h, D.w n h ∈ U) : ArrayData R α β m q c e B U where
  M := subLattice D.M U
  P := subOp D.semiP hp
  Q := subOp D.semiQ hq
  w := D.subArray hw
  fg := subLattice_fg D.fg U
  span := subLattice_span D.span U
  stableP := subOp_stable D.semiP hp D.stableP
  stableQ := subOp_stable D.semiQ hq D.stableQ
  semiP := subOp_semi D.semiP hp
  semiQ := subOp_semi D.semiQ hq
  comm x := Subtype.ext (D.comm x.val)
  survives n hn := by
    obtain ⟨h,he⟩ := D.survives n (hb hn)
    refine ⟨h,fun e => he ?_⟩
    rw [← D.subArray_val hw hn h, e]
    rfl
  xeq n hn h := by
    apply Subtype.ext
    change (D.subArray hw n (H.X^m * h)).val = c n • D.P (D.subArray hw n h).val
    rw [D.subArray_val hw hn, D.subArray_val hw hn, D.xeq n (hb hn)]
  yeq n hn h := by
    apply Subtype.ext
    change (D.subArray hw n (H.Y^m * h)).val = e n • D.Q (D.subArray hw n h).val
    rw [D.subArray_val hw hn, D.subArray_val hw hn, D.yeq n (hb hn)]
  zeq n hn h := by
    apply Subtype.ext
    change (D.subArray hw n (H.Z * h)).val = (2:K) • (D.subArray hw n h).val
    rw [D.subArray_val hw hn, D.subArray_val hw hn, D.zeq n (hb hn)]
  triangle n hn h := by
    apply Subtype.ext
    change (D.subArray hw n h).val = (D.subArray hw n (h * (H.τ^n) H.X)).val +
      (D.subArray hw n (h * (H.τ^n) H.Y)).val
    rw [D.subArray_val hw hn, D.subArray_val hw hn, D.subArray_val hw hn,
      D.triangle n (hb hn)]

/-- If each chosen array survives in the quotient, project all equations to that quotient. -/
def projection (hw : ∀ n ∈ B, ∃ h, U.mkQ (D.w n h) ≠ 0) :
    ArrayData R α β m q c e B (V ⧸ U) where
  M := quotLattice D.M U
  P := quotOp D.semiP hp
  Q := quotOp D.semiQ hq
  w n h := U.mkQ (D.w n h)
  fg := quotLattice_fg D.fg U
  span := quotLattice_span D.span U
  stableP := quotOp_stable D.semiP hp D.stableP
  stableQ := quotOp_stable D.semiQ hq D.stableQ
  semiP := quotOp_semi D.semiP hp
  semiQ := quotOp_semi D.semiQ hq
  comm x := by
    obtain ⟨x,rfl⟩ := U.mkQ_surjective x
    rw [quotOp_mk, quotOp_mk, quotOp_mk, quotOp_mk, D.comm, map_smul]
  survives := hw
  xeq n hn h := by rw [D.xeq n (hb hn), map_smul, quotOp_mk]
  yeq n hn h := by rw [D.yeq n (hb hn), map_smul, quotOp_mk]
  zeq n hn h := by rw [D.zeq n (hb hn), map_smul]
  triangle n hn h := by rw [D.triangle n (hb hn), map_add]

end K55.ArrayData
