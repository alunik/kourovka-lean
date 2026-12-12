import K55.ResidueTwists

/-! Absorb the twist at one index into the two semilinear operators. -/

noncomputable section
set_option autoImplicit false
namespace K55

variable {K : Type} [Field K] {R : Subring K} {α β : K ≃+* K}
  {m : ℕ} {q : K} {c e : ℕ → K} {A T : Set ℕ}
  {V : Type} [AddCommGroup V] [Module K V]

namespace Twists

lemma div_unit {a b : K} (ha : a ≠ 0 ∧ a ∈ R ∧ a⁻¹ ∈ R)
    (hb : b ≠ 0 ∧ b ∈ R ∧ b⁻¹ ∈ R) : a/b ≠ 0 ∧ a/b ∈ R ∧ (a/b)⁻¹ ∈ R := by
  refine ⟨div_ne_zero ha.1 hb.1, ?_, ?_⟩
  · rw [div_eq_mul_inv]; exact R.mul_mem ha.2.1 hb.2.2
  · rw [inv_div, div_eq_mul_inv]; exact R.mul_mem hb.2.1 ha.2.2

lemma rebase (h : Twists R α β c e A) (hT : T ⊆ A) {n₀ : ℕ} (hn₀ : n₀ ∈ T) :
    Twists R α β (fun n => c n / c n₀) (fun n => e n / e n₀) T where
  cunit n hn := div_unit (h.cunit n (hT hn)) (h.cunit n₀ (hT hn₀))
  eunit n hn := div_unit (h.eunit n (hT hn)) (h.eunit n₀ (hT hn₀))
  cocycle n hn := by
    rw [map_div₀, map_div₀, div_mul_div_comm, div_mul_div_comm,
      h.cocycle n (hT hn), h.cocycle n₀ (hT hn₀)]

end Twists

namespace ArrayData

private def twistOp (P : V ≃+ V) (a : K) (ha : a ≠ 0) : V ≃+ V where
  toFun x := a • P x
  invFun y := P.symm (a⁻¹ • y)
  left_inv x := by simp [inv_smul_smul₀ ha]
  right_inv y := by simp [smul_inv_smul₀ ha]
  map_add' x y := by rw [map_add, smul_add]

private lemma stable_twist (M : Submodule R V) (P : V ≃+ V) (h : ∀ x, P x ∈ M ↔ x ∈ M)
    (a : K) (ha : a ≠ 0 ∧ a ∈ R ∧ a⁻¹ ∈ R) (x : V) : a • P x ∈ M ↔ x ∈ M := by
  refine Iff.trans ?_ (h x)
  constructor
  · intro hx
    have h' : a⁻¹ • a • P x ∈ M := M.smul_mem (⟨_,ha.2.2⟩ : R) hx
    rwa [inv_smul_smul₀ ha.1] at h'
  · exact fun hx => M.smul_mem (⟨_,ha.2.1⟩ : R) hx

def rebase (B : ArrayData R α β m q c e A V) (h : Twists R α β c e A) (hT : T ⊆ A)
    {n₀ : ℕ} (hn₀ : n₀ ∈ T) :
    ArrayData R α β m q (fun n => c n / c n₀) (fun n => e n / e n₀) T V where
  M := B.M
  P := twistOp B.P (c n₀) (h.cunit n₀ (hT hn₀)).1
  Q := twistOp B.Q (e n₀) (h.eunit n₀ (hT hn₀)).1
  w := B.w
  fg := B.fg
  span := B.span
  stableP := stable_twist B.M B.P B.stableP _ (h.cunit n₀ (hT hn₀))
  stableQ := stable_twist B.M B.Q B.stableQ _ (h.eunit n₀ (hT hn₀))
  semiP a x := by
    change c n₀ • B.P (a • x) = α a • c n₀ • B.P x
    rw [B.semiP, smul_comm]
  semiQ a x := by
    change e n₀ • B.Q (a • x) = β a • e n₀ • B.Q x
    rw [B.semiQ, smul_comm]
  comm x := by
    change e n₀ • B.Q (c n₀ • B.P x) = q • c n₀ • B.P (e n₀ • B.Q x)
    rw [B.semiQ, B.comm, B.semiP, ← mul_smul, mul_comm (e n₀), h.cocycle n₀ (hT hn₀),
      smul_comm _ q, mul_smul, smul_comm (α _)]
  survives n hn := B.survives n (hT hn)
  xeq n hn x := by
    change B.w n _ = (c n / c n₀) • c n₀ • B.P (B.w n x)
    rw [B.xeq n (hT hn), ← mul_smul, div_mul_cancel₀ _ (h.cunit n₀ (hT hn₀)).1]
  yeq n hn x := by
    change B.w n _ = (e n / e n₀) • e n₀ • B.Q (B.w n x)
    rw [B.yeq n (hT hn), ← mul_smul, div_mul_cancel₀ _ (h.eunit n₀ (hT hn₀)).1]
  zeq n hn := B.zeq n (hT hn)
  triangle n hn := B.triangle n (hT hn)

end ArrayData
end K55
