import K55.ResidueRebase
import K55.ResidueScale

/-! Descent of the scalar twists, including the coboundary due to rescaling. -/

noncomputable section
set_option autoImplicit false
namespace K55.Residue

variable {K k : Type} [Field K] [Field k] [Algebra k K] {D : Step K}
  {α β : K ≃+* K} {σ τ : k ≃+* k} {c e : ℕ → K} {A : Set ℕ}

/-- The scalar compatibility required for residue descent. -/
structure Compatible (C : Constants D k) (α β : K ≃+* K) (σ τ : k ≃+* k) : Prop where
  lower : ∀ x ∈ D.T, x⁻¹ ∈ D.T → D.v x = 1 → ∃ y ∈ C.R, y⁻¹ ∈ C.R ∧ algebraMap k K y = x
  restrictP : ∀ x : k, α (algebraMap k K x) = algebraMap k K (σ x)
  restrictQ : ∀ x : k, β (algebraMap k K x) = algebraMap k K (τ x)
  commute : ∀ x, β (α x) = α (β x)
  factorP : ∃ a ∈ C.R, a⁻¹ ∈ C.R ∧ α D.t = algebraMap k K a * D.t
  factorQ : ∃ b ∈ C.R, b⁻¹ ∈ C.R ∧ β D.t = algebraMap k K b * D.t

lemma zpow_mem {R : Subring k} {a : k} (ha : a ∈ R) (ha' : a⁻¹ ∈ R) (j : ℤ) :
    a ^ j ∈ R := by
  cases j with
  | ofNat n => simpa using R.pow_mem ha n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact R.pow_mem ha' _

namespace Compatible
variable {C : Constants D k} (H : Compatible C α β σ τ)

include H in
lemma lift_one {a : k} {γ : K ≃+* K} (ha : a ∈ C.R) (ha' : a⁻¹ ∈ C.R)
    (hg : γ D.t = algebraMap k K a * D.t) (j : ℕ → ℤ)
    (hc : ∀ n ∈ A, c n ≠ 0 ∧ c n ∈ D.T ∧ (c n)⁻¹ ∈ D.T) (hv : ∀ n ∈ A, D.v (c n) = 1) :
    ∃ d : ℕ → k, (∀ n ∈ A, d n ≠ 0 ∧ d n ∈ C.R ∧ (d n)⁻¹ ∈ C.R) ∧
      ∀ n ∈ A, algebraMap k K (d n) = c n * (γ D.t / D.t) ^ j n := by
  have ha0 : a ≠ 0 := by
    intro e
    rw [e, map_zero, zero_mul] at hg
    exact D.t_ne (γ.injective (hg.trans (map_zero γ).symm))
  choose! b hb hb' eb using fun n hn =>
    H.lower _ (hc n hn).2.1 (hc n hn).2.2 (hv n hn)
  refine ⟨fun n => b n * a ^ j n, ?_, ?_⟩
  · intro n hn
    have hb0 : b n ≠ 0 := by
      intro e
      have h := eb n hn
      rw [e, map_zero] at h
      exact (hc _ hn).1 h.symm
    refine ⟨mul_ne_zero hb0 (zpow_ne_zero _ ha0), C.R.mul_mem (hb n hn)
      (zpow_mem ha ha' _), ?_⟩
    rw [mul_inv, ← zpow_neg]
    exact C.R.mul_mem (hb' n hn) (zpow_mem ha ha' _)
  · intro n hn
    rw [map_mul, eb n hn, map_zpow₀, hg, mul_div_cancel_right₀ _ D.t_ne]

include H in
lemma lift_twists (hc : Twists D.T α β c e A)
    (hv : ∀ n ∈ A, D.v (c n) = 1 ∧ D.v (e n) = 1) (j : ℕ → ℤ) :
    ∃ d f : ℕ → k, Twists C.R σ τ d f A ∧
      (∀ n ∈ A, algebraMap k K (d n) = c n * (α D.t / D.t) ^ j n) ∧
      (∀ n ∈ A, algebraMap k K (f n) = e n * (β D.t / D.t) ^ j n) := by
  obtain ⟨a, ha, ha', hα⟩ := H.factorP
  obtain ⟨b, hb, hb', hβ⟩ := H.factorQ
  obtain ⟨d, hd, ed⟩ := H.lift_one ha ha' hα j hc.cunit (fun n hn => (hv n hn).1)
  obtain ⟨f, hf, ef⟩ := H.lift_one hb hb' hβ j hc.eunit (fun n hn => (hv n hn).2)
  refine ⟨d, f, ⟨hd, hf, ?_⟩, ed, ef⟩
  intro n hn
  have hc' : β (α D.t / D.t) * (β D.t / D.t) = α (β D.t / D.t) * (α D.t / D.t) := by
    rw [map_div₀, map_div₀, div_mul_div_cancel₀ ((map_ne_zero β).mpr D.t_ne),
      div_mul_div_cancel₀ ((map_ne_zero α).mpr D.t_ne), H.commute]
  apply (algebraMap k K).injective
  rw [map_mul, map_mul, ← H.restrictP, ← H.restrictQ, ed n hn, ef n hn,
    map_mul, map_mul α, map_zpow₀, map_zpow₀, mul_mul_mul_comm, ← mul_zpow,
    hc.cocycle n hn, hc', mul_mul_mul_comm (α (e n)), ← mul_zpow]

end Compatible
end K55.Residue
