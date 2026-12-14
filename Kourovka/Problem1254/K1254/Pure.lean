import K1254.Term
import Mathlib.Topology.Instances.Real.Lemmas

/-! Pure shifts, the top coordinate of a term, and simultaneous conjugation. -/

noncomputable section

namespace K1254

/-- The pure shift by a real number. -/
def R (x : ℝ) : W := ⟨x, fun _ => 0⟩

@[simp] theorem r_R (x : ℝ) : (R x).r = x := rfl
@[simp] theorem f_R (x s : ℝ) : (R x).f s = 0 := rfl
@[simp] theorem R_zero : R 0 = 0 := rfl

namespace T

variable {I : Type}

/-- All terms evaluated on pure shifts are pure shifts. -/
theorem pure (t : T I) (w : I → W) (hw : ∀ i s, (w i).f s = 0) (s : ℝ) :
    (t.eval w).f s = 0 := by
  induction t generalizing s with
  | var i => exact hw i s
  | zero => rfl
  | neg x ih => simp [eval, ih]
  | add x y hx hy | sup x y hx hy | inf x y hx hy => simp [eval, hx, hy]

/-- Continuity only requires control of the shifts, even when the fibres vary. -/
theorem cont (t : T I) (f : ℝ × ℝ → I → W)
    (h : ∀ i, Continuous fun v => (f v i).r) :
    Continuous fun v => (t.eval (f v)).r := by
  induction t with
  | var i => exact h i
  | zero => exact continuous_const
  | add x y hx hy => exact hx.add hy
  | neg x hx => exact hx.neg
  | sup x y hx hy => exact hx.max hy
  | inf x y hx hy => exact hx.min hy

/-- Simultaneously scaling the input shifts by a positive constant scales the output shift. -/
theorem hom (t : T I) (a b : I → W) (c : ℝ) (hc : 0 < c)
    (h : ∀ i, (b i).r = c * (a i).r) :
    (t.eval b).r = c * (t.eval a).r := by
  induction t with
  | var i => exact h i
  | zero => simp [eval]
  | add x y hx hy => simp only [eval, W.r_add, hx, hy, mul_add]
  | neg x hx => simp only [eval, W.r_neg, hx, mul_neg]
  | sup x y hx hy =>
    simp only [eval, W.r_sup, hx, hy]
    exact (mul_max_of_nonneg _ _ hc.le).symm
  | inf x y hx hy =>
    simp only [eval, W.r_inf, hx, hy]
    exact (mul_min_of_nonneg _ _ hc.le).symm

/-- Inner automorphisms preserve every lattice-group term. -/
theorem conj (t : T I) (a : I → W) (g : W) :
    t.eval (fun i => -g + a i + g) = -g + t.eval a + g := by
  induction t with
  | var i => rfl
  | zero => simp [eval]
  | add x y hx hy =>
    simp only [eval, hx, hy]
    simp [add_assoc]
  | neg x hx =>
    simp only [eval, hx]
    simp [neg_add_rev, add_assoc]
  | sup x y hx hy => simp only [eval, hx, hy, add_sup, sup_add]
  | inf x y hx hy => simp only [eval, hx, hy, add_inf, inf_add]

end T

end K1254
