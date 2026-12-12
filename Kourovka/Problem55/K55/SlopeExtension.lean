import K55.SlopeGraph

/-! Equal scales are stable under arbitrary semilinear extensions. -/

noncomputable section
set_option autoImplicit false

namespace K55

open Finset

section

variable {K E F : Type*} [NormedField K]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]

namespace SlopeGauge

def pull (p : SlopeGauge K E) (e : F ≃ₗ[K] E) : SlopeGauge K F where
  toFun y := p (e y)
  nonneg y := p.nonneg _
  zero_iff y := by rw [p.zero_iff, map_eq_zero_iff e e.injective]
  add_le x y := by rw [map_add]; exact p.add_le _ _
  smul a y := by rw [map_smul,p.smul]

def prod (p : SlopeGauge K E) (p' : SlopeGauge K F) {c : ℝ} (hc : 0 < c) :
    SlopeGauge K (E × F) where
  toFun x := max (p x.1) (c * p' x.2)
  nonneg x := (p.nonneg _).trans (le_max_left ..)
  zero_iff x := by
    constructor
    · intro h
      have h1 : p x.1 = 0 := le_antisymm ((le_max_left ..).trans h.le) (p.nonneg _)
      have h2 : c * p' x.2 = 0 :=
        le_antisymm ((le_max_right ..).trans h.le) (mul_nonneg hc.le (p'.nonneg _))
      exact Prod.ext ((p.zero_iff _).mp h1)
        ((p'.zero_iff _).mp ((mul_eq_zero.mp h2).resolve_left hc.ne'))
    · rintro rfl
      simp
  add_le x y := by
    apply max_le
    · exact (p.add_le _ _).trans (max_le_max (le_max_left ..) (le_max_left ..))
    · refine (mul_le_mul_of_nonneg_left (p'.add_le x.2 y.2) hc.le).trans ?_
      rw [mul_max_of_nonneg _ _ hc.le]
      exact max_le_max (le_max_right ..) (le_max_right ..)
  smul a x := by
    change max (p (a • x.1)) (c * p' (a • x.2)) = ‖a‖ * max (p x.1) (c * p' x.2)
    rw [p.smul,p'.smul,mul_left_comm c,mul_max_of_nonneg _ _ (norm_nonneg a)]

lemma add_eq (p : SlopeGauge K E) (x y : E) (h : p y < p x) : p (x+y) = p x := by
  refine le_antisymm ((p.add_le x y).trans (max_le le_rfl h.le)) ?_
  have h' := p.add_le (x+y) ((-1 : K) • y)
  rw [p.smul,norm_neg,norm_one,one_mul,neg_one_smul,add_neg_cancel_right] at h'
  exact (le_max_iff.mp h').resolve_right h.not_ge

end SlopeGauge

namespace SlopeBlock

def act (P : SlopeBlock K E F) (z : E × F) := (P.left z.1 + P.err z.2,P.right z.2)

lemma prod_scale (P : SlopeBlock K E F) (p : SlopeGauge K E) (p' : SlopeGauge K F)
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (h1 : ∀ x, p (P.left x) = r * p x) (h2 : ∀ y, p' (P.right y) = r * p' y)
    (hb : ∀ y, p (P.err y) ≤ r * (c * p' y)) (z : E × F) :
    p.prod p' hc (P.act z) = r * p.prod p' hc z := by
  obtain ⟨x,y⟩ := z
  change max (p (P.left x + P.err y)) (c * p' (P.right y)) = r * max (p x) (c * p' y)
  rw [h2,mul_left_comm c r,mul_max_of_nonneg _ _ hr.le]
  rcases le_or_gt (p x) (c * p' y) with h|h
  · have h' := mul_le_mul_of_nonneg_left h hr.le
    have hu := p.add_le (P.left x) (P.err y)
    rw [h1] at hu
    rw [max_eq_right (hu.trans (max_le h' (hb y))),max_eq_right h']
  · have h' : p (P.err y) < p (P.left x) := by
      rw [h1]
      exact (hb y).trans_lt (mul_lt_mul_of_pos_left h hr)
    rw [p.add_eq _ _ h',h1]

end SlopeBlock

end

section
variable {K E F : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F] [FiniteDimensional K F]

namespace SlopeBlock

theorem errBound (P : SlopeBlock K E F) (p : SlopeGauge K E) (p' : SlopeGauge K F) :
    ∃ B : ℝ, 0 < B ∧ ∀ y, p (P.err y) ≤ B * p' y := by
  let b := Module.finBasis K F
  choose D hD hd using fun i ↦ p'.coordBound (b.coord i)
  let f := fun i ↦ D i * p (P.err (b i))
  obtain ⟨C,hC⟩ := (Set.finite_range f).bddAbove
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right ..),fun y ↦ ?_⟩
  have e : P.err y = ∑ i, P.err (b.repr y i • b i) := by
    simpa only [b.sum_repr] using map_sum P.err (fun i ↦ b.repr y i • b i) univ
  rw [e]
  apply p.sum_le _ _ (mul_nonneg ((zero_le_one' ℝ).trans (le_max_right ..)) (p'.nonneg y))
  intro i _
  rw [P.err_smul,p.smul,P.right.σ_norm]
  have hi : ‖b.repr y i‖ ≤ D i * p' y := hd i y
  calc
    _ ≤ (D i * p' y) * p (P.err (b i)) := mul_le_mul_of_nonneg_right hi (p.nonneg _)
    _ = f i * p' y := by unfold f; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((hC (Set.mem_range_self i)).trans
      (le_max_left ..)) (p'.nonneg y)

theorem equal_scales (P Q : SlopeBlock K E F) (p : SlopeGauge K E) (p' : SlopeGauge K F)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hP₁ : ∀ x, p (P.left x) = r * p x) (hP₂ : ∀ y, p' (P.right y) = r * p' y)
    (hQ₁ : ∀ x, p (Q.left x) = s * p x) (hQ₂ : ∀ y, p' (Q.right y) = s * p' y) :
    ∃ p'' : SlopeGauge K (E × F), (∀ z, p'' (P.act z) = r * p'' z) ∧
      ∀ z, p'' (Q.act z) = s * p'' z := by
  obtain ⟨B,hB,hb⟩ := P.errBound p p'
  obtain ⟨D,hD,hd⟩ := Q.errBound p p'
  let c := max (B/r) (D/s)
  have hc : 0 < c := (div_pos hB hr).trans_le (le_max_left ..)
  refine ⟨p.prod p' hc,P.prod_scale p p' hr hc hP₁ hP₂ ?_,
    Q.prod_scale p p' hs hc hQ₁ hQ₂ ?_⟩
  · intro y
    rw [← mul_assoc,mul_comm r c]
    exact (hb y).trans (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hr).mp (show B/r ≤ c from le_max_left ..)) (p'.nonneg y))
  · intro y
    rw [← mul_assoc,mul_comm s c]
    exact (hd y).trans (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hs).mp (show D/s ≤ c from le_max_right ..)) (p'.nonneg y))

end SlopeBlock
end
end K55
