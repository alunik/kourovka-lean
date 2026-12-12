import K55.SlopeGraph

/-! The norm of a semilinear determinant and its value on a pure factor. -/

noncomputable section
set_option autoImplicit false
namespace K55

open Module Finset Function

namespace SlopeOp
section
variable {K E ι : Type*} [NormedField K] [AddCommGroup E] [Module K E]
    [Fintype ι] [DecidableEq ι] (P : SlopeOp K E) (b : Basis ι K E)

def matrix : Matrix ι ι K := b.toMatrix (fun i ↦ P (b i))

omit [Fintype ι] [DecidableEq ι] in
lemma matrix_apply (i j : ι) : P.matrix b i j = b.repr (P (b j)) i := rfl

lemma matrix_mul (v : ι → E) :
    b.toMatrix (fun i ↦ P (v i)) = P.matrix b * P.σ.mapMatrix (b.toMatrix v) := by
  ext i j
  rw [Basis.toMatrix_apply, Matrix.mul_apply]
  have h : P (v j) = ∑ k, P (b.repr (v j) k • b k) := by
    simpa only [b.sum_repr] using map_sum P.toAddEquiv (fun k ↦ b.repr (v j) k • b k) univ
  rw [h, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  apply sum_congr rfl
  intro k _
  rw [P.smul,map_smul,Finsupp.smul_apply,smul_eq_mul,mul_comm]
  rfl

lemma det_mul_norm (v : ι → E) :
    ‖(b.toMatrix (fun i ↦ P (v i))).det‖ = ‖(P.matrix b).det‖ * ‖(b.toMatrix v).det‖ := by
  rw [P.matrix_mul, Matrix.det_mul,norm_mul,← RingEquiv.map_det,P.σ_norm]

lemma det_inv_mul : ‖(P.inv.matrix b).det‖ * ‖(P.matrix b).det‖ = 1 := by
  simpa only [matrix,P.inv_apply, Basis.toMatrix_self,Matrix.det_one,norm_one] using
    (P.inv.det_mul_norm b (fun i ↦ P (b i))).symm

lemma det_norm_same (c : Basis ι K E) : ‖(P.matrix b).det‖ = ‖(P.matrix c).det‖ := by
  have hne : ‖(b.toMatrix c).det‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    have h := congrArg Matrix.det (b.toMatrix_mul_toMatrix_flip c)
    rw [Matrix.det_mul,Matrix.det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  apply mul_right_cancel₀ hne
  rw [← P.det_mul_norm b c, mul_comm ‖(P.matrix c).det‖,← norm_mul,← Matrix.det_mul]
  rw [matrix, Basis.toMatrix_mul_toMatrix]

lemma det_norm_eq {κ : Type*} [Fintype κ] [DecidableEq κ] (c : Basis κ K E) :
    ‖(P.matrix b).det‖ = ‖(P.matrix c).det‖ := by
  let e : ι ≃ κ := Fintype.equivOfCardEq
    ((finrank_eq_card_basis b).symm.trans (finrank_eq_card_basis c))
  rw [← P.det_norm_same (b.reindex e) c]
  have he : P.matrix (b.reindex e) = (P.matrix b).submatrix e.symm e.symm := by
    ext i j
    simp [matrix,Basis.toMatrix_apply]
  rw [he,Matrix.det_submatrix_equiv_self]

def detNorm [FiniteDimensional K E] := ‖(P.matrix (Module.finBasis K E)).det‖

lemma detNorm_eq [FiniteDimensional K E] :
    P.detNorm = ‖(P.matrix b).det‖ := P.det_norm_eq _ b

lemma det_iter (n : ℕ) :
    ‖(b.toMatrix (fun i ↦ P^[n] (b i))).det‖ = ‖(P.matrix b).det‖ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [iterate_succ_apply']
    rw [P.det_mul_norm b (fun i ↦ P^[n] (b i)),ih,pow_succ']

end
end SlopeOp

section
variable {K E ι : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [Fintype ι] [DecidableEq ι]

omit [CompleteSpace K] in
private lemma norm_sign (s : ℤˣ) (a : K) : ‖s • a‖ = ‖a‖ := by
  rcases Int.units_eq_one_or s with h|h <;> simp [h, Units.smul_def]

lemma SlopeGauge.det_bound (p : SlopeGauge K E) (b : Basis ι K E) :
    ∃ C : ℝ, ∀ v : ι → E, ‖(b.toMatrix v).det‖ ≤ C * ∏ i, p (v i) := by
  choose D hD hd using fun i ↦ p.coordBound (b.coord i)
  refine ⟨∑ σ : Equiv.Perm ι, ∏ i, D (σ i),fun v ↦ ?_⟩
  rw [Matrix.det_apply,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro σ _
  rw [norm_sign,norm_prod,← Finset.prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hd (σ i) (v i))

lemma SlopeOp.det_le_scale (P : SlopeOp K E) (p : SlopeGauge K E) (b : Basis ι K E)
    {r : ℝ} (hr : 0 < r) (h : ∀ x, p (P x) = r * p x) :
    ‖(P.matrix b).det‖ ≤ r ^ Fintype.card ι := by
  obtain ⟨C,hC⟩ := p.det_bound b
  have hit (n : ℕ) (x : E) : p (P^[n] x) = r^n * p x := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply',h,ih,pow_succ',mul_assoc]
  by_contra! hgt
  have hr' : 0 < r ^ Fintype.card ι := by positivity
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C * ∏ i, p (b i)) ((one_lt_div hr').mpr hgt)
  apply hn.not_ge
  rw [div_pow,div_le_iff₀ (by positivity),← P.det_iter b]
  refine (hC _).trans_eq ?_
  simp only [hit,prod_mul_distrib,prod_const,card_univ]
  rw [pow_right_comm r n]
  ring

theorem SlopeOp.detNorm_scale (P : SlopeOp K E) (p : SlopeGauge K E)
    {r : ℝ} (hr : 0 < r) (h : ∀ x, p (P x) = r * p x) :
    P.detNorm = r ^ finrank K E := by
  let b := Module.finBasis K E
  rw [P.detNorm_eq b]
  have hu := P.det_le_scale p b hr h
  have hl := P.inv.det_le_scale p b (inv_pos.mpr hr) (P.inv_scale p hr h)
  rw [Fintype.card_fin,inv_pow] at hl
  rw [Fintype.card_fin] at hu
  refine le_antisymm hu ?_
  have h' := mul_le_mul_of_nonneg_right hl (norm_nonneg (P.matrix b).det)
  rw [P.det_inv_mul,← div_eq_inv_mul] at h'
  exact (one_le_div (by positivity)).mp h'

end
end K55
