import K55.SlopeBase

/-! Splitting a semilinear block with unequal scales by contraction of graphs. -/

noncomputable section
set_option autoImplicit false

namespace K55

open Function
open scoped NNReal

section
variable {K E F : Type*} [NormedField K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F]

def SlopeOp.inv (P : SlopeOp K E) : SlopeOp K E where
  toAddEquiv := P.toAddEquiv.symm
  σ := P.σ.symm
  σ_norm a := by simpa using (P.σ_norm (P.σ.symm a)).symm
  smul a x := by
    apply P.toAddEquiv.injective
    rw [AddEquiv.apply_symm_apply,P.smul,RingEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]

@[simp] lemma SlopeOp.inv_apply (P : SlopeOp K E) (x : E) : P.inv (P x) = x :=
  P.toAddEquiv.symm_apply_apply x

@[simp] lemma SlopeOp.apply_inv (P : SlopeOp K E) (x : E) : P (P.inv x) = x :=
  P.toAddEquiv.apply_symm_apply x

lemma SlopeOp.inv_scale (P : SlopeOp K E) (p : SlopeGauge K E) {r : ℝ}
    (hr : 0 < r) (h : ∀ x, p (P x) = r * p x) (x : E) : p (P.inv x) = r⁻¹ * p x := by
  have e := h (P.inv x)
  rw [P.apply_inv] at e
  rw [e,inv_mul_cancel_left₀ hr.ne']

lemma SlopeOp.sub (P : SlopeOp K E) (x y : E) : P (x-y) = P x - P y :=
  map_sub P.toAddEquiv x y

end

structure SlopeBlock (K E F : Type*) [NormedField K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] where
  left : SlopeOp K E
  right : SlopeOp K F
  err : F →+ E
  sig_eq : left.σ = right.σ
  err_smul : ∀ (a : K) y, err (a • y) = right.σ a • err y

namespace SlopeBlock

section
variable {K E F : Type*} [NormedField K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F]

variable (P Q : SlopeBlock K E F)

def graph (M : F →ₗ[K] E) : F →ₗ[K] E where
  toFun y := P.left (M (P.right.inv y)) + P.err (P.right.inv y)
  map_add' x y := by
    rw [P.right.inv.add,map_add,P.left.add,map_add P.err,add_add_add_comm]
  map_smul' a y := by
    change P.left (M (P.right.inv (a • y))) + P.err (P.right.inv (a • y)) =
      a • (P.left (M (P.right.inv y)) + P.err (P.right.inv y))
    rw [P.right.inv.smul,map_smul,P.left.smul,P.err_smul,P.sig_eq,smul_add]
    simp only [SlopeOp.inv,RingEquiv.apply_symm_apply]

@[simp] lemma graph_apply (M : F →ₗ[K] E) (y : F) :
    P.graph M (P.right y) = P.left (M y) + P.err y := by
  change P.left (M (P.right.inv (P.right y))) + P.err (P.right.inv (P.right y)) = _
  rw [P.right.inv_apply]

lemma graph_fixed (M : F →ₗ[K] E) :
    P.graph M = M ↔ ∀ y, P.left (M y) + P.err y = M (P.right y) := by
  constructor
  · intro h y
    rw [← P.graph_apply,h]
  · intro h
    ext x
    obtain ⟨y,rfl⟩ := P.right.toAddEquiv.surjective x
    rw [P.graph_apply,h]

def inv : SlopeBlock K E F where
  left := P.left.inv
  right := P.right.inv
  err := - (P.left.inv.toAddEquiv.toAddMonoidHom.comp
    (P.err.comp P.right.inv.toAddEquiv.toAddMonoidHom))
  sig_eq := congrArg RingEquiv.symm P.sig_eq
  err_smul a y := by
    change - P.left.inv (P.err (P.right.inv (a • y))) =
      P.right.inv.σ a • - P.left.inv (P.err (P.right.inv y))
    rw [P.right.inv.smul,P.err_smul,P.left.inv.smul,smul_neg]
    simp only [SlopeOp.inv,P.sig_eq,RingEquiv.apply_symm_apply]

lemma inv_graph_fixed (M : F →ₗ[K] E) : P.inv.graph M = M ↔ P.graph M = M := by
  rw [P.inv.graph_fixed,P.graph_fixed]
  constructor
  · intro h y
    have e := h (P.right y)
    change P.left.inv (M (P.right y)) + -P.left.inv (P.err (P.right.inv (P.right y))) =
      M (P.right.inv (P.right y)) at e
    rw [P.right.inv_apply] at e
    have e' := congrArg P.left e
    rw [← sub_eq_add_neg,P.left.sub,P.left.apply_inv,P.left.apply_inv] at e'
    exact (sub_eq_iff_eq_add.mp e').symm
  · intro h y
    change P.left.inv (M y) + -P.left.inv (P.err (P.right.inv y)) = M (P.right.inv y)
    apply P.left.toAddEquiv.injective
    rw [← sub_eq_add_neg,P.left.sub,P.left.apply_inv,P.left.apply_inv]
    exact sub_eq_iff_eq_add.mpr (by rw [h,P.right.apply_inv])

def CommutesUpTo (q : K) : Prop :=
  (∀ y, P.right (Q.right y) = q • Q.right (P.right y)) ∧
  ∀ x y, P.left (Q.left x + Q.err y) + P.err (Q.right y) =
    q • (Q.left (P.left x + P.err y) + Q.err (P.right y))

lemma CommutesUpTo.graph_comm {P Q : SlopeBlock K E F} {q : K}
    (h : P.CommutesUpTo Q q) (M : F →ₗ[K] E) : P.graph (Q.graph M) = Q.graph (P.graph M) := by
  ext z
  obtain ⟨y,rfl⟩ := P.right.toAddEquiv.surjective z
  obtain ⟨x,rfl⟩ := Q.right.toAddEquiv.surjective y
  rw [P.graph_apply,Q.graph_apply,h.1,map_smul,Q.graph_apply,P.graph_apply,h.2]

end

section Normed

variable {K E F : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E]
    [NormedAddCommGroup F] [NormedSpace K F] [FiniteDimensional K F]

private theorem graph_contraction (P : SlopeBlock K E F)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r < s)
    (h1 : ∀ x, ‖P.left x‖ = r * ‖x‖) (h2 : ∀ y, ‖P.right y‖ = s * ‖y‖) :
    ∃! M : F →ₗ[K] E, P.graph M = M := by
  let := FiniteDimensional.complete K E
  let A : (F →L[K] E) → (F →L[K] E) := fun M ↦
    LinearMap.toContinuousLinearMap (P.graph M.toLinearMap)
  let c : ℝ≥0 := ⟨r / s, (div_pos hr hs).le⟩
  have hC : ContractingWith c A := by
    refine ⟨show r / s < 1 from (div_lt_one hs).mpr hrs, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro M N
    rw [dist_eq_norm,dist_eq_norm]
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg c.property (norm_nonneg _))
    intro y
    obtain ⟨z,rfl⟩ := P.right.toAddEquiv.surjective y
    change ‖P.graph M.toLinearMap (P.right z) - P.graph N.toLinearMap (P.right z)‖ ≤
      r/s * ‖M-N‖ * ‖P.right z‖
    rw [P.graph_apply,P.graph_apply,add_sub_add_right_eq_sub,← P.left.sub,h1,h2]
    calc
      _ ≤ r * (‖M-N‖ * ‖z‖) := mul_le_mul_of_nonneg_left ((M-N).le_opNorm z) hr.le
      _ = _ := by field_simp
  let M := ContractingWith.fixedPoint A hC
  refine ⟨M.toLinearMap, ?_, ?_⟩
  · exact congrArg ContinuousLinearMap.toLinearMap hC.fixedPoint_isFixedPt.eq
  · intro N hN
    have h : IsFixedPt A (LinearMap.toContinuousLinearMap N) := by
      exact congrArg LinearMap.toContinuousLinearMap hN
    exact congrArg ContinuousLinearMap.toLinearMap (hC.fixedPoint_unique h)

end Normed

section

variable {K E F : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup F] [Module K F] [FiniteDimensional K F]

omit [CompleteSpace K] [FiniteDimensional K E] in
private theorem core (p : SlopeGauge K E) :
    letI : Norm E := ⟨p⟩
    NormedSpace.Core K E := by
  let : Norm E := ⟨p⟩
  exact {
    norm_nonneg := p.nonneg
    norm_smul := p.smul
    norm_triangle := fun x y ↦ (p.add_le x y).trans (max_le
      (le_add_of_nonneg_right (p.nonneg y)) (le_add_of_nonneg_left (p.nonneg x)))
    norm_eq_zero_iff := p.zero_iff }

theorem unique_graph_lt (P : SlopeBlock K E F) (p : SlopeGauge K E) (p' : SlopeGauge K F)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r < s)
    (h1 : ∀ x, p (P.left x) = r * p x) (h2 : ∀ y, p' (P.right y) = s * p' y) :
    ∃! M : F →ₗ[K] E, P.graph M = M := by
  let : Norm E := ⟨p⟩
  let : Norm F := ⟨p'⟩
  let := NormedAddCommGroup.ofCore (core p)
  let := NormedAddCommGroup.ofCore (core p')
  let := NormedSpace.ofCore (core p)
  let := NormedSpace.ofCore (core p')
  exact graph_contraction P hr hs hrs h1 h2

theorem unique_graph_ne (P : SlopeBlock K E F) (p : SlopeGauge K E) (p' : SlopeGauge K F)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s)
    (h1 : ∀ x, p (P.left x) = r * p x) (h2 : ∀ y, p' (P.right y) = s * p' y) :
    ∃! M : F →ₗ[K] E, P.graph M = M := by
  rcases hrs.lt_or_gt with h|h
  · exact P.unique_graph_lt p p' hr hs h h1 h2
  · have e := P.inv.unique_graph_lt p p' (inv_pos.mpr hr) (inv_pos.mpr hs)
      (by simpa only [one_div] using one_div_lt_one_div_of_lt hs h)
      (P.left.inv_scale p hr h1) (P.right.inv_scale p' hs h2)
    simpa only [P.inv_graph_fixed] using e

/-- An invariant complement exists when one of the two scale pairs is unequal. -/
theorem split (P Q : SlopeBlock K E F) {q : K} (h : P.CommutesUpTo Q q)
    (p : SlopeGauge K E) (p' : SlopeGauge K F)
    {r₁ r₂ s₁ s₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hrs : r₁ ≠ s₁ ∨ r₂ ≠ s₂)
    (hP₁ : ∀ x, p (P.left x) = r₁ * p x) (hP₂ : ∀ y, p' (P.right y) = s₁ * p' y)
    (hQ₁ : ∀ x, p (Q.left x) = r₂ * p x) (hQ₂ : ∀ y, p' (Q.right y) = s₂ * p' y) :
    ∃ M : F →ₗ[K] E, (∀ y, P.left (M y) + P.err y = M (P.right y)) ∧
      ∀ y, Q.left (M y) + Q.err y = M (Q.right y) := by
  rcases hrs with hne|hne
  · obtain ⟨M,hM,huni⟩ := P.unique_graph_ne p p' hr₁ hs₁ hne hP₁ hP₂
    exact ⟨M,(P.graph_fixed M).mp hM,(Q.graph_fixed M).mp
      (huni (Q.graph M) ((h.graph_comm M).trans (congrArg Q.graph hM)))⟩
  · obtain ⟨M,hM,huni⟩ := Q.unique_graph_ne p p' hr₂ hs₂ hne hQ₁ hQ₂
    exact ⟨M,(P.graph_fixed M).mp (huni (P.graph M) ((h.graph_comm M).symm.trans (congrArg P.graph hM))),
      (Q.graph_fixed M).mp hM⟩

end
end SlopeBlock
end K55
