import K1618.ShiftSpec
import K1618.Target

/-! The vector recurrence and its interpretation as a product of two conjugates. -/

noncomputable section
namespace K1618.Shift

variable {Q A B W : Type} [Group Q] [AddCommGroup A] [AddCommGroup B] [Group W]
  [LinearOrder W] {S : Stage Q A} {E : Step S B} {m : ℕ} {D : Signed S} {U : Deep D m}

/-- Iteration begins at the seed, so its first step gives the vector denoted by v₀. -/
def b (E : Step S B) (r : ℕ) : B :=
  ((fun x => x + E.act (S.base S.seed) x)^[r]) E.v

theorem b_zero : b E 0 = E.v := rfl

theorem b_succ (r : ℕ) : b E (r+1) = b E r + E.act (S.base S.seed) (b E r) :=
  Function.iterate_succ_apply' _ _ _

theorem kernel [LinearOrder B] (hp : Positive U E) (r : ℕ) : E.f (b E (r+1)) = 0 := by
  induction r with
  | zero => rw [b_succ, b_zero, map_add, E.equiv, E.fv, hp.neg, add_neg_cancel]
  | succ r ih => rw [b_succ, map_add, E.equiv, ih, map_zero, add_zero]

variable (L : ShiftSpec E W)

/-- The first positive shift maps to the zeroth letter of the auxiliary group. -/
theorem q_seed : L.q (L.δ (L.v E.v)) = S.base S.seed := by
  simpa only [zero_add, pow_one, Stage.letter, Stage.base] using L.q_shift 0

variable [LinearOrder B]

theorem conjugate (hp : Positive U E) (r : ℕ) :
    L.δ (L.v E.v) * L.v (b E r) * (L.δ (L.v E.v))⁻¹ =
      L.v (E.act (S.base S.seed) (b E r)) := by
  cases r with
  | zero => exact L.conj_seed
  | succ r => rw [L.conj_ker _ _ (kernel hp r), q_seed]

theorem double_vector (hp : Positive U E) (r : ℕ) :
    doubleConj (L.δ (L.v E.v)) (L.v (b E r)) = L.v (b E (r+1)) := by
  rw [doubleConj, conjugate L hp, b_succ, L.v_add]

theorem growth (hp : Positive U E) {w : W} (hw : L.q w = S.base U.a) (r : ℕ) :
    w * L.v (b E (r+1)) * w⁻¹ = L.v (b E (r+1+1)) * L.v (b E (r+1)) := by
  have hp' : E.act (S.base U.a) (b E (r+1)) =
      b E (r+1) + b E (r+1) + E.act (S.base S.seed) (b E (r+1)) := hp.deform (r+1)
  rw [L.conj_ker _ _ (kernel hp r), hw, hp', ← L.v_add, b_succ (E := E) (r+1)]
  congr 1
  abel

end K1618.Shift
