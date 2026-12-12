import K1484.Words
import K1484.AffineBase
import K1484.ChangesRing

/-! The commutator selects a common origin exactly on anticommuting linear parts. -/
namespace K1484.Aff
open scoped commutatorElement

variable {R : Type} [Ring R] {H : Subgroup Rˣ}

@[simp] theorem mT_trans (a : Aff H) (v : R) : mT a (trans v) = trans ((1-valR a.lin)*v) := by
  rw [mT, commutatorElement_def, mul_assoc (trans v), mul_assoc (trans v),
    trans_inv, conj_trans, trans_mul, sub_mul, one_mul, mul_neg, sub_eq_add_neg]

@[simp] theorem mL_trans (a b : Aff H) (u v : R) :
    mL a b (trans u) (trans v) = trans (-((1+valR b.lin)*u+(1+valR a.lin)*v)) := by
  simp [mL, add_mul]

@[simp] theorem moveBy_pt (s : R) (a : H) (u v : R) :
    moveBy (pt s a u) (trans u) (trans v) = pt s a v := by
  simp [moveBy, add_assoc]

theorem pt_mul (s : R) (A B : H) (p q : R) :
    pt s A p * pt s B q = pt s (A * B) (p + valR A * q) := by
  apply Aff.ext
  · simp only [pt_tr, pt_lin, mul_tr, valR_mul]
    noncomm_ring
  · rfl

private theorem comm_eq {G : Type} [Group G] {a b c : G} :
    ⁅a,b⁆ = c ↔ a * b = c * (b * a) := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_assoc]

private theorem anti_comm {A B : H} (ha : valR A * valR B = -(valR B * valR A)) :
    valR ⁅A,B⁆ = -1 := by
  simp only [commutatorElement_def, valR_mul]
  rw [ha, neg_mul, mul_assoc (valR B), valR_mul_inv, mul_one, neg_mul, valR_mul_inv]

private theorem centered_comm {A B : H} {p q : R}
    (ha : valR A * valR B = -(valR B * valR A))
    (hr : (1 + valR B) * p + (1 + valR A) * q = 0) (s : R) :
    ⁅pt s A p, pt s B q⁆ = pt s ⁅A,B⁆ 0 := by
  have hk : A * B = ⁅A,B⁆ * (B * A) := comm_eq.mp rfl
  have hv : p + valR A * q = -(q + valR B * p) := by
    rw [eq_neg_iff_add_eq_zero]
    rw [← hr]
    noncomm_ring
  rw [comm_eq, pt_mul, pt_mul s B, pt_mul, anti_comm ha, neg_one_mul, zero_add, hv, ← hk]

variable [CharP R 3]

private theorem triple (u : R) : u + u + u = 0 := by
  have h : ((3 : ℕ) : R) = 0 := CharP.cast_eq_zero R 3
  have hc : (1 : R) + 1 + 1 = 0 := by
    simpa only [Nat.cast_succ, Nat.cast_zero, zero_add] using h
  simpa only [add_mul, one_mul, zero_mul] using congrArg (fun r : R => r * u) hc

/-- The common origin and the two centered translations of a given active pair. -/
theorem center (a b : Aff H)
    (ha : valR a.lin * valR b.lin = -(valR b.lin * valR a.lin)) :
    ∃ s p q : R, pt s a.lin p = a ∧ pt s b.lin q = b ∧
      (1 + valR b.lin) * p + (1 + valR a.lin) * q = 0 := by
  let s := Changes.L a.lin b.lin a.tr b.tr
  refine ⟨s, a.tr - (1 - valR a.lin) * s, b.tr - (1 - valR b.lin) * s, ?_, ?_,
    Changes.decoded_rel ha a.tr b.tr⟩
  · apply Aff.ext <;> simp
  · apply Aff.ext <;> simp

/-- If the linear parts commute the cubed commutator is the identity. -/
theorem sel_comm {a b : Aff H} (hc : valR a.lin * valR b.lin = valR b.lin * valR a.lin)
    (g : Aff H) : sel a b g = 1 := by
  have hlin : a.lin * b.lin = b.lin * a.lin := valR_injective hc
  have ht : ⁅a,b⁆ = trans (H := H) ⁅a,b⁆.tr := by
    apply Aff.ext
    · rfl
    · simp only [commutatorElement_def, mul_lin, inv_lin, trans_lin]
      rw [hlin, mul_inv_cancel_right, mul_inv_cancel]
  have hp : ⁅a,b⁆ ^ (3 : ℕ) = 1 := by
    rw [ht, pow_succ, pow_two, trans_mul, trans_mul, triple, trans_zero]
  rw [sel, hp, commutatorElement_def]
  simp

/-- On an anticommuting pair, the selector reads the translation at the common origin. -/
theorem sel_pt {A B : H} {p q : R}
    (ha : valR A * valR B = -(valR B * valR A))
    (hr : (1 + valR B) * p + (1 + valR A) * q = 0)
    (s : R) (G : H) (u : R) :
    sel (pt s A p) (pt s B q) (pt s G u) = trans u := by
  have hk := anti_comm ha
  have hk2 : ⁅A,B⁆ * ⁅A,B⁆ = 1 := by
    apply valR_injective
    rw [valR_mul, hk, neg_mul_neg, one_mul, valR_one]
  have hkG : ⁅A,B⁆ * G = G * ⁅A,B⁆ := by
    apply valR_injective
    rw [valR_mul, valR_mul, hk, neg_one_mul, mul_neg_one]
  have hp : pt s ⁅A,B⁆ 0 * pt s ⁅A,B⁆ 0 = 1 := by
    rw [pt_mul, hk2]
    apply Aff.ext <;> simp
  have hu : u + u = -u := eq_neg_iff_add_eq_zero.mpr (triple u)
  rw [sel, centered_comm ha hr s, pow_succ, pow_two, hp, one_mul, comm_eq, pt_mul,
    pt_mul s G, trans_pt, hk, neg_one_mul, zero_add, mul_zero, add_zero, hu, hkG]

end K1484.Aff
