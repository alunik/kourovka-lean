import K55.SlopeLift
import K55.ResidueBound

/-! A stable finite Laurent module gives cancellation of the two determinant weights. -/

noncomputable section
set_option autoImplicit false
namespace K55
open Function Finset Module

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem basis_in_laurent [FiniteDimensional K V] {T : Subring K} (M : Submodule T V)
    (h : Submodule.span K (M : Set V) = ⊤) :
    ∃ b : Basis (Fin (finrank K V)) K V, ∀ i, b i ∈ M := by
  have e := Submodule.exists_fun_fin_finrank_span_eq K (M : Set V)
  rw [h,finrank_top] at e
  obtain ⟨f,hf,hsp,hi⟩ := e
  let b := Basis.mk hi hsp.ge
  exact ⟨b,fun i ↦ by simpa [b] using hf i⟩

section
variable [Fintype ι] [DecidableEq ι]

lemma SlopeOp.detNorm_inv_mul {L W : Type*} [NormedField L] [AddCommGroup W]
    [Module L W] [FiniteDimensional L W] (P : SlopeOp L W) :
    P.inv.detNorm * P.detNorm = 1 := P.det_inv_mul (Module.finBasis L W)

lemma SlopeOp.detNorm_pos {L W : Type*} [NormedField L] [AddCommGroup W]
    [Module L W] [FiniteDimensional L W] (P : SlopeOp L W) : 0 < P.detNorm :=
  lt_of_le_of_ne (norm_nonneg _) (right_ne_zero_of_mul_eq_one P.detNorm_inv_mul).symm

lemma SlopePlace.det_iter_coords (w : SlopePlace K) (b : Basis ι K V) (P : V ≃+ V)
    (R : SlopeOp w.FieldAt (ι → w.FieldAt))
    (hR : ∀ x, R (w.coords b x) = w.coords b (P x)) (n : ℕ) :
    w.v (b.toMatrix (fun i ↦ P^[n] (b i))).det = R.detNorm ^ n := by
  let c := Pi.basisFun w.FieldAt ι
  have h (i : ι) : R^[n] (c i) = w.coords b (P^[n] (b i)) := by
    induction n with
    | zero => exact (w.coords_basis b i).symm
    | succ n ih => rw [iterate_succ_apply', ih,hR,iterate_succ_apply']
  have he : w.incl.mapMatrix (b.toMatrix (fun i ↦ P^[n] (b i))) =
      c.toMatrix (fun i ↦ R^[n] (c i)) := by
    ext i j
    rw [Basis.toMatrix_apply,h]
    exact (Pi.basisFun_repr w.FieldAt ι (w.coords b (P^[n] (b j))) i).symm
  rw [← w.incl_norm, RingHom.map_det,he,R.det_iter,R.detNorm_eq c]

omit [Fintype ι] [DecidableEq ι] in
lemma SlopePlace.inv_coords (w : SlopePlace K) (b : Basis ι K V) (P : V ≃+ V)
    (R : SlopeOp w.FieldAt (ι → w.FieldAt))
    (hR : ∀ x, R (w.coords b x) = w.coords b (P x)) (x : V) :
    R.inv (w.coords b x) = w.coords b (P.symm x) := by
  obtain ⟨y,rfl⟩ := P.surjective x
  rw [← hR,R.inv_apply,P.symm_apply_apply]

variable (D : Residue.Step K) [IsFractionRing D.S K]

lemma clear_laurent_det (M : Submodule D.T V) (hM : M.FG) (b : Basis ι K V) :
    ∃ d : K, d ≠ 0 ∧ ∀ v : ι → V, (∀ i, v i ∈ M) → d * (b.toMatrix v).det ∈ D.T := by
  choose d _hd hd0 h using fun i ↦ D.clear_coordinate M hM (b.coord i)
  refine ⟨∏ i, d i, Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hd0 i),fun v hv ↦ ?_⟩
  let A : Matrix ι ι D.T := Matrix.of fun i j ↦ ⟨d i * b.coord i (v j),h i _ (hv j)⟩
  have he : D.T.subtype.mapMatrix A = Matrix.of (fun i j ↦ d i * b.toMatrix v i j) := by
    ext i j
    rfl
  rw [← Matrix.det_mul_column,← he,← RingHom.map_det]
  exact A.det.property

variable (w u : SlopePlace K) (b : Basis ι K V) (M : Submodule D.T V)
    (hM : M.FG) (hb : ∀ i, b i ∈ M)
    (hu : ∀ a ∈ D.T, a ≠ 0 → 1 ≤ w.v a * u.v a)
    (P : V ≃+ V) (R : SlopeOp w.FieldAt (ι → w.FieldAt))
    (S : SlopeOp u.FieldAt (ι → u.FieldAt))
    (hR : ∀ x, R (w.coords b x) = w.coords b (P x))
    (hS : ∀ x, S (u.coords b x) = u.coords b (P x))

include hM hb hu hR hS in
lemma det_product_lower (hP : ∀ x ∈ M, P x ∈ M) : 1 ≤ R.detNorm * S.detNorm := by
  obtain ⟨d,hd,h⟩ := clear_laurent_det D M hM b
  have hpos : 0 < w.v d * u.v d := mul_pos (w.v.pos hd) (u.v.pos hd)
  by_contra! hlt
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hpos) hlt
  let v (i : ι) := P^[n] (b i)
  have hm (i : ι) : v i ∈ M := by
    unfold v
    clear hn
    induction n with
    | zero => exact hb _
    | succ n ih => rw [iterate_succ_apply']; exact hP _ ih
  have e : w.v (b.toMatrix v).det = R.detNorm ^ n := w.det_iter_coords b P R hR n
  have e' : u.v (b.toMatrix v).det = S.detNorm ^ n := u.det_iter_coords b P S hS n
  have hne : (b.toMatrix v).det ≠ 0 :=
    w.v.pos_iff.mp (by rw [e]; exact pow_pos R.detNorm_pos n)
  have hh := hu _ (h v hm) (mul_ne_zero hd hne)
  rw [map_mul,map_mul,e,e'] at hh
  apply ((lt_div_iff₀ hpos).mp hn).not_ge
  rw [mul_pow]
  convert hh using 1
  ring

include hM hb hu hR hS in
theorem det_product (hP : ∀ x ∈ M, P x ∈ M) (hPi : ∀ x ∈ M, P.symm x ∈ M) :
    R.detNorm * S.detNorm = 1 := by
  have h₁ := det_product_lower D w u b M hM hb hu P R S hR hS hP
  have h₂ := det_product_lower D w u b M hM hb hu P.symm R.inv S.inv
    (w.inv_coords b P R hR) (u.inv_coords b P S hS) hPi
  refine le_antisymm ?_ h₁
  have e := mul_le_mul_of_nonneg_right h₂ (zero_le_one.trans h₁)
  rwa [one_mul,mul_mul_mul_comm,R.detNorm_inv_mul,S.detNorm_inv_mul,one_mul] at e

end
end K55
