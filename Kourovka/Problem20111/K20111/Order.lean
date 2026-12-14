import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

noncomputable section
open MvPowerSeries
namespace K20111
abbrev k := ZMod 3
abbrev R := MvPowerSeries Bool k
abbrev V := Bool → R
def O (n : ℕ) (f : R) : Prop := (n : ℕ∞) ≤ f.order
def Deep (n : ℕ) (v : V) : Prop := ∀ i, O n (v i)
def vec (i : Bool) (f : R) : V := fun j => if j = i then f else 0

variable {m n : ℕ} {f g : R} {v w : V}

theorem O.zero (n : ℕ) : O n 0 := by simp [O]
theorem O.mono (h : O n f) (hle : m ≤ n) : O m f :=
  le_trans (Nat.cast_le.mpr hle) h
theorem O.add (h : O n f) (h' : O n g) : O n (f+g) :=
  le_trans (le_min h h') min_order_le_add
theorem O.neg (h : O n f) : O n (-f) := by simpa [O] using h
theorem O.sub (h : O n f) (h' : O n g) : O n (f-g) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg
theorem O.mul (h : O m f) (h' : O n g) : O (m+n) (f*g) := by
  unfold O; rw [Nat.cast_add]; exact le_trans (add_le_add h h') le_order_mul
theorem O.any (f : R) : O 0 f := by simp [O]
theorem O.mul_left (h : O n f) (g : R) : O n (g*f) := by
  simpa using (O.any g).mul h
theorem O.mul_right (h : O n f) (g : R) : O n (f*g) := h.mul (O.any g)
theorem O.X (i : Bool) : O 1 (MvPowerSeries.X i) := by
  simp [O, one_le_order_iff_constCoeff_eq_zero]
theorem O.pow (h : O n f) (a : ℕ) : O (n*a) (f^a) := by
  induction a with
  | zero => exact O.any _
  | succ a ih => rw [Nat.mul_succ, pow_succ]; exact ih.mul h
theorem Deep.hs (h : Deep 1 v) : HasSubst v :=
  hasSubst_of_constantCoeff_zero fun i => by
    apply one_le_order_iff_constCoeff_eq_zero.mp
    simpa [O] using h i
theorem O.subst (h : O n f) {w : V} (hw : ∀ i, O 1 (w i)) :
    O n (MvPowerSeries.subst w f) := by
  refine le_trans h (le_trans ?_ (le_order_subst (Deep.hs hw) f))
  exact le_mul_of_one_le_left' (le_iInf fun i => by simpa [O] using hw i)
theorem Deep.zero (n : ℕ) : Deep n 0 := fun _ => O.zero n
theorem Deep.add (h : Deep n v) (h' : Deep n w) : Deep n (v+w) :=
  fun i => (h i).add (h' i)
theorem Deep.neg (h : Deep n v) : Deep n (-v) := fun i => (h i).neg
theorem Deep.sub (h : Deep n v) (h' : Deep n w) : Deep n (v-w) :=
  fun i => (h i).sub (h' i)
theorem Deep.mono (h : Deep n v) (hle : m ≤ n) : Deep m v :=
  fun i => (h i).mono hle
theorem deep_vec (i : Bool) {n : ℕ} {f : R} (h : O n f) : Deep n (vec i f) := by
  intro j; unfold vec; split <;> first | exact h | exact O.zero _
end K20111
