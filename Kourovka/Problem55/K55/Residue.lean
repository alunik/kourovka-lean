import K55.ResidueLower

/-! Reduction of a balanced family of twisted arrays in the invariant gauge. -/

noncomputable section
set_option autoImplicit false
namespace K55
open Residue

variable {K k V : Type} [Field K] [Field k] [Algebra k K] {D : Step K}
  [AddCommGroup V] [Module K V] [Module k V] [IsScalarTower k K V]
  {α β : K ≃+* K} {σ τ : k ≃+* k} {c e : ℕ → K} {A T : Set ℕ}
  {m : ℕ} {q : K} {q₀ : k} {C : Constants D k}

namespace Residue.Constants

lemma scaled_eq (C : Constants D k) (p : Gauge D.v V) (P : V ≃+ V)
    (hp : ∀ x, p (P x) = p x) (hP : ∀ (r : K) x, P (r • x) = α r • P x)
    (j : ℤ) {x y : V} {a : K} {b : k} (h : y = a • P x)
    (hb : algebraMap k K b = a * (α D.t / D.t) ^ j) (hx : p (D.t ^ (-j) • x) ≤ 1)
    (hy : p (D.t ^ (-j) • y) ≤ 1) :
    C.reduce p _ hy = b • C.op p P hp (C.reduce p _ hx) := by
  have eb : D.t ^ (-j) • y = b • P (D.t ^ (-j) • x) := by
    rw [h, hP, ← IsScalarTower.algebraMap_smul K b, hb, map_zpow₀, ← mul_smul, ← mul_smul,
      div_zpow, zpow_neg, zpow_neg, div_eq_mul_inv]
    have hα : α D.t ^ j ≠ 0 := zpow_ne_zero _ ((map_ne_zero α).mpr D.t_ne)
    rw [mul_assoc a, mul_right_comm _ _ (α D.t ^ j)⁻¹, mul_inv_cancel₀ hα, one_mul, mul_comm a]
  have h' : p (b • P (D.t ^ (-j) • x)) ≤ 1 := by rwa [← eb]
  rw [C.op_reduce, ← C.reduce_smul p b _ h']
  exact C.reduce_congr p eb

end Residue.Constants

namespace ArrayData
variable [CharZero k] [IsNoetherianRing D.S] [IsFractionRing D.S K]

theorem residue_isometric (B : ArrayData D.T α β m q c e A V)
    (H : Compatible C α β σ τ) (hm : 0 < m) (hq : algebraMap k K q₀ = q)
    (hc : Twists D.T α β c e A) (hv : ∀ n ∈ A, D.v (c n) = 1 ∧ D.v (e n) = 1)
    (p : Gauge D.v V) (hp : ∀ x, p (B.P x) = p x) (hp' : ∀ x, p (B.Q x) = p x)
    {ι : Type*} [Finite ι] (b : Module.Basis ι K V)
    (h : ∀ i, ∃ U : ℝ, 0 < U ∧ ∀ x, p x ≤ 1 → D.v (b.coord i x) ≤ U) :
    ∃ d f : ℕ → k, Twists C.R σ τ d f A ∧
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module k W) (_ : FiniteDimensional k W),
    Nonempty (ArrayData C.R σ τ m q₀ d f A W) := by
  classical
  have h2 : D.v 2 = 1 := by simpa only [map_ofNat] using C.trivial 2 (by norm_num)
  have scale (n : ℕ) (hn : n ∈ A) :
      ∃ j : ℤ, (∀ x, p (D.t ^ (-j) • B.w n x) ≤ 1) ∧
        ∃ x, D.v D.t < p (D.t ^ (-j) • B.w n x) := by
    apply scale_array D p _ hm (B.survives n hn)
    · intro x; rw [B.xeq n hn, p.smul, (hv n hn).1, one_mul, hp]
    · intro x; rw [B.yeq n hn, p.smul, (hv n hn).2, one_mul, hp']
    · intro x; rw [B.zeq n hn, p.smul, h2, one_mul]
  choose! j hj hz using scale
  obtain ⟨d,f,ht,hd,hf⟩ := H.lift_twists hc hv j
  let : Module.Finite D.S (D.bounded p B.M) := D.bounded_finite p B.M B.fg b h
  let w : ℕ → K55.H → C.Space p :=
    fun n x => if hn : n ∈ A then C.reduce p _ (hj n hn x) else 0
  refine ⟨d, f, ht, C.Space p, inferInstance, inferInstance, C.space_finite p B.M B.span, ⟨{
    M := C.image p B.M
    P := C.op p B.P hp
    Q := C.op p B.Q hp'
    w := w
    fg := C.image_fg p B.M
    span := C.image_spans p B.M B.span
    stableP := C.op_mem_image p B.P hp B.M B.stableP
    stableQ := C.op_mem_image p B.Q hp' B.M B.stableQ
    semiP := C.op_semi p B.P hp σ ?_
    semiQ := C.op_semi p B.Q hp' τ ?_
    comm := C.op_commute p B.P hp B.Q hp' q₀ ?_
    survives := ?_
    xeq := ?_
    yeq := ?_
    zeq := ?_
    triangle := ?_
  }⟩⟩
  · intro r x
    rw [← IsScalarTower.algebraMap_smul K, B.semiP, H.restrictP, IsScalarTower.algebraMap_smul]
  · intro r x
    rw [← IsScalarTower.algebraMap_smul K, B.semiQ, H.restrictQ, IsScalarTower.algebraMap_smul]
  · intro x; rw [B.comm, ← IsScalarTower.algebraMap_smul K q₀, hq]
  · intro n hn
    obtain ⟨x, hx⟩ := hz n hn
    exact ⟨x, by simpa only [w, dite_eq_left hn, ne_eq, C.reduce_eq_zero, not_le] using hx⟩
  · intro n hn x
    simp only [w, dite_eq_left hn]
    exact C.scaled_eq p B.P hp B.semiP (j n) (B.xeq n hn x) (hd n hn) _ _
  · intro n hn x
    simp only [w, dite_eq_left hn]
    exact C.scaled_eq p B.Q hp' B.semiQ (j n) (B.yeq n hn x) (hf n hn) _ _
  · intro n hn x
    simp only [w, dite_eq_left hn]
    rw [← C.reduce_smul p 2 _ ((C.smul_le p 2 _).trans (hj n hn x))]
    apply C.reduce_congr p
    rw [B.zeq n hn, ← IsScalarTower.algebraMap_smul K (2 : k), map_ofNat, smul_comm]
  · intro n hn x
    simp only [w, dite_eq_left hn]
    rw [← C.reduce_add p _ _ ((p.add_le _ _).trans
      (max_le (hj n hn (x * (K55.H.τ^n) K55.H.X)) (hj n hn (x * (K55.H.τ^n) K55.H.Y))))]
    apply C.reduce_congr p
    rw [B.triangle n hn x, smul_add]

/-- Pass from simultaneous balance of the twists to a family over the
residue field with a finite spanning module over the lower ring. -/
theorem residue (B : ArrayData D.T α β m q c e A V) (H : Compatible C α β σ τ)
    (hm : 0 < m) (hq : algebraMap k K q₀ = q) (hc : Twists D.T α β c e A)
    (hT : T ⊆ A) {n₀ : ℕ} (hn₀ : n₀ ∈ T)
    (hv : ∀ n ∈ T, D.v (c n) = D.v (c n₀) ∧ D.v (e n) = D.v (e n₀))
    (p : Gauge D.v V) (hp : ∀ x, p (c n₀ • B.P x) = p x) (hp' : ∀ x, p (e n₀ • B.Q x) = p x)
    {ι : Type*} [Finite ι] (b : Module.Basis ι K V)
    (h : ∀ i, ∃ U : ℝ, 0 < U ∧ ∀ x, p x ≤ 1 → D.v (b.coord i x) ≤ U) :
    ∃ d f : ℕ → k, Twists C.R σ τ d f T ∧
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module k W) (_ : FiniteDimensional k W),
    Nonempty (ArrayData C.R σ τ m q₀ d f T W) := by
  refine (B.rebase hc hT hn₀).residue_isometric H hm hq (hc.rebase hT hn₀) ?_ p hp hp' b h
  intro n hn
  obtain ⟨hd,hf⟩ := hv n hn
  rw [map_div₀, map_div₀, hd, hf]
  exact ⟨div_self (D.v.pos_iff.mpr (hc.cunit _ (hT hn₀)).1).ne',
    div_self (D.v.pos_iff.mpr (hc.eunit _ (hT hn₀)).1).ne'⟩

end ArrayData
end K55
