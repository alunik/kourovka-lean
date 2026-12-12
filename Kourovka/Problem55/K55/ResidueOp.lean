import K55.ResidueSpan

/-! Isometries descend to the residue space and preserve the reduced Laurent module. -/

noncomputable section
set_option autoImplicit false
namespace K55.Residue.Constants

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {D : Step K}
  {k : Type*} [Field k] [Algebra k K] [Module k V] [IsScalarTower k K V]
  (C : Constants D k) (p : Gauge D.v V)

lemma reduce_congr {x y : V} {hx : p x ≤ 1} {hy : p y ≤ 1} (e : x = y) :
    C.reduce p x hx = C.reduce p y hy := by subst y; rfl

variable (P : V ≃+ V) (hp : ∀ x, p (P x) = p x)

private def induced : C.Space p → C.Space p :=
  Quotient.lift (s := (C.small p).quotientRel)
    (fun x => C.reduce p (P x.val) ((hp x.val).le.trans x.property)) (by
      intro x y h
      change (C.small p).quotientRel x y at h
      rw [Submodule.quotientRel_def] at h
      apply (Submodule.Quotient.eq _).mpr
      change p (P x.val - P y.val) ≤ D.v D.t
      rw [← map_sub, hp]
      exact h)

/-- Induced additive automorphism for an isometry. -/
def op : C.Space p ≃+ C.Space p where
  toFun := C.induced p P hp
  invFun := C.induced p P.symm (fun x => by rw [← hp (P.symm x), P.apply_symm_apply])
  left_inv := by
    intro y
    obtain ⟨x, hx, rfl⟩ := C.reduce_surjective p y
    exact C.reduce_congr p (hx := by rw [P.symm_apply_apply]; exact hx)
      (P.symm_apply_apply x)
  right_inv := by
    intro y
    obtain ⟨x, hx, rfl⟩ := C.reduce_surjective p y
    exact C.reduce_congr p (hx := by rw [P.apply_symm_apply]; exact hx)
      (P.apply_symm_apply x)
  map_add' := by
    intro y z
    obtain ⟨x, hx, rfl⟩ := C.reduce_surjective p y
    obtain ⟨w, hw, rfl⟩ := C.reduce_surjective p z
    have h₁ : p (P x) ≤ 1 := (hp x).le.trans hx
    have h₂ : p (P w) ≤ 1 := (hp w).le.trans hw
    have h₃ := (p.add_le _ _).trans (max_le h₁ h₂)
    exact C.reduce_congr p (hx := by change p (P (x+w)) ≤ 1; rw [map_add]; exact h₃) (hy := h₃) (map_add P x w)

lemma op_reduce (x : V) (hx : p x ≤ 1) :
    C.op p P hp (C.reduce p x hx) = C.reduce p (P x) ((hp x).le.trans hx) := rfl

lemma op_semi (σ : k ≃+* k) (hσ : ∀ (r : k) x, P (r • x) = σ r • P x)
    (r : k) (y : C.Space p) : C.op p P hp (r • y) = σ r • C.op p P hp y := by
  obtain ⟨x, hx, rfl⟩ := C.reduce_surjective p y
  have h : p (r • x) ≤ 1 := (C.smul_le p _ _).trans hx
  have h' : p (σ r • P x) ≤ 1 := (C.smul_le p _ _).trans ((hp x).le.trans hx)
  rw [← C.reduce_smul p r hx h, C.op_reduce, C.op_reduce,
    ← C.reduce_smul p _ _ h']
  exact C.reduce_congr p (hσ r x)

lemma op_mem_image (M : Submodule D.T V) (hM : ∀ x, P x ∈ M ↔ x ∈ M)
    (y : C.Space p) : C.op p P hp y ∈ C.image p M ↔ y ∈ C.image p M := by
  constructor
  · rintro ⟨z, hz, h, e⟩
    have hz' : P.symm z ∈ M := (hM _).mp (by rwa [P.apply_symm_apply])
    have h' : p (P.symm z) ≤ 1 := by rwa [← hp (P.symm z), P.apply_symm_apply]
    refine ⟨_, hz', h', (C.op p P hp).injective ?_⟩
    rw [C.op_reduce, ← e]
    exact C.reduce_congr p (P.apply_symm_apply _)
  · rintro ⟨x, hx, h, rfl⟩
    exact ⟨_, (hM x).mpr hx, (hp x).le.trans h, rfl⟩

lemma op_commute (Q : V ≃+ V) (hq : ∀ x, p (Q x) = p x) (q : k)
    (h : ∀ x, Q (P x) = q • P (Q x)) (y : C.Space p) :
    C.op p Q hq (C.op p P hp y) = q • C.op p P hp (C.op p Q hq y) := by
  obtain ⟨x, hx, rfl⟩ := C.reduce_surjective p y
  have h' : p (q • P (Q x)) ≤ 1 := by rwa [← h, hq, hp]
  rw [C.op_reduce, C.op_reduce, C.op_reduce, C.op_reduce,
    ← C.reduce_smul p q _ h']
  exact C.reduce_congr p (h x)

end K55.Residue.Constants
