import K55.SlopeTwists

/-!
For a simple global action, the two completed actions force a common twist on an
infinite subfamily. The reweighted generators preserve a gauge with coordinate bounds.
-/
noncomputable section
set_option autoImplicit false
namespace K55.ArrayData
open Module

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V] {α β : K ≃+* K}
    {m : ℕ} {q : K} {c e : ℕ → K} {A : Set ℕ}

theorem two_places (D : Residue.Step K) [IsFractionRing D.S K]
    (B : ArrayData D.T α β m q c e A V) (hs : B.Simple)
    (hm : 0 < m) (hA : A.Infinite) (ht : Twists D.T α β c e A)
    (w u : SlopePlace K) (hD : w.v = D.v) (hθ : u.θ = w.θ)
    (hv : ∀ x : K, x ≠ 0 → ∃ z : ℤ, Real.log (w.v x) = w.θ * z)
    (hu : ∀ a ∈ D.T, a ≠ 0 → 1 ≤ w.v a * u.v a)
    (hw2 : w.v 2 = 1) (hu2 : u.v 2 = 1)
    (hwq : w.v q = 1) (huq : u.v q = 1)
    (hα : ∀ a, w.v (α a) = w.v a) (hβ : ∀ a, w.v (β a) = w.v a)
    (hα' : ∀ a, u.v (α a) = u.v a) (hβ' : ∀ a, u.v (β a) = u.v a)
    (hc : ∀ a, α (β a) = β (α a)) :
    ∃ T ⊆ A, T.Infinite ∧ ∃ n₀ ∈ T,
      (∀ n ∈ T, D.v (c n) = D.v (c n₀) ∧ D.v (e n) = D.v (e n₀)) ∧
      ∃ p : Residue.Gauge D.v V, (∀ x, p (c n₀ • B.P x) = p x) ∧
        (∀ x, p (e n₀ • B.Q x) = p x) ∧
        ∃ b : Basis (Fin (finrank K V)) K V,
          ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ x, p x ≤ 1 → D.v (b.coord i x) ≤ C := by
  obtain ⟨b,hb⟩ := basis_in_laurent B.M B.span
  have hfin : Nonempty (Fin (finrank K V)) := ⟨⟨0,finrank_pos⟩⟩
  let P₀ := w.liftOp b B.P α B.semiP hα
  let Q₀ := w.liftOp b B.Q β B.semiQ hβ
  let P₁ := u.liftOp b B.P α B.semiP hα'
  let Q₁ := u.liftOp b B.Q β B.semiQ hβ'
  have hp := w.liftOp_coords b B.P α B.semiP hα
  have hq := w.liftOp_coords b B.Q β B.semiQ hβ
  have hp' := u.liftOp_coords b B.P α B.semiP hα'
  have hq' := u.liftOp_coords b B.Q β B.semiQ hβ'

  have comm (x : K) : β (α x) = α (β x) := (hc x).symm
  obtain ⟨L⟩ := w.local_slopes b hp hq hs hwq
    (w.liftOp_comm b B.Q β B.semiQ hβ B.P α B.semiP hα comm B.comm)
  obtain ⟨M⟩ := u.local_slopes b hp' hq' hs huq
    (u.liftOp_comm b B.Q β B.semiQ hβ' B.P α B.semiP hα' comm B.comm)
  have h1 := det_product D w u b B.M B.fg hb hu B.P P₀ P₁ hp hp'
    (fun x ↦ (B.stableP x).mpr)
    (fun x hx ↦ (B.stableP _).mp (by rwa [AddEquiv.apply_symm_apply]))
  have h2 := det_product D w u b B.M B.fg hb hu B.Q Q₀ Q₁ hq hq'
    (fun x ↦ (B.stableQ x).mpr)
    (fun x hx ↦ (B.stableQ _).mp (by rwa [AddEquiv.apply_symm_apply]))
  have hdet := pairedSlopes_zero hθ L M P₀.detNorm_pos Q₀.detNorm_pos P₁.detNorm_pos
    Q₁.detNorm_pos h1 h2
  obtain ⟨T,hT,hTi,n₀,hn₀,h,p,hP,hQ,hb⟩ :=
    B.effective_zero hm hA ht L M hw2 hu2 hθ hv hu hdet
  rw [← hD]
  exact ⟨T,hT,hTi,n₀,hn₀,h,p,hP,hQ,b,hb⟩

end K55.ArrayData
