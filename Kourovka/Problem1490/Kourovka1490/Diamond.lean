import Mathlib

/-!
# Four diagonals at the first double

The argument follows Avitabile and Jurman, *Diamonds in thin Lie algebras*,
pp. 602, 604, 607. The indices here count the number of entries after Y.
Thus v = E X Y n has degree n+1 and the double has degree j = n+2.
The signed diagonal recurrence avoids division by small factorials.
-/

namespace Kourovka1490.Diamond

variable {L : Type*} [LieRing L]

/-- Left normed iteration, starting at Y. -/
def E (X Y : L) : ℕ → L
  | 0 => Y
  | k+1 => ⁅E X Y k,X⁆

theorem E_step (X Y : L) (k : ℕ) : E X Y (k+1) = ⁅E X Y k,X⁆ := rfl

def Quiet (X Y : L) (n : ℕ) : Prop := ∀ k < n, ⁅E X Y k,Y⁆ = 0

variable {X Y : L} {n : ℕ}

theorem jac (u v w : L) : ⁅u,⁅v,w⁆⁆ = ⁅⁅u,v⁆,w⁆ - ⁅⁅u,w⁆,v⁆ := by
  rw [leibniz_lie, sub_eq_add_neg, lie_skew]

theorem quiet_bracket (h : Quiet X Y n) {i k : ℕ} (hi : i+k < n) :
    ⁅E X Y k,E X Y i⁆ = 0 := by
  induction i generalizing k with
  | zero => exact h k (by omega)
  | succ i ih =>
    rw [E_step X Y i, jac, ih (k := k) (by omega), ← E_step X Y k,
      ih (k := k+1) (by omega), zero_lie, sub_zero]

theorem bY (h : Quiet X Y n) (hn : 1 < n) : ⁅⁅E X Y n,Y⁆,Y⁆ = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hz : ⁅⁅Y,X⁆,Y⁆ = 0 := h 1 hn
  have e := congrArg (fun z => ⁅E X Y m,z⁆) hz
  change ⁅E X Y m,⁅⁅Y,X⁆,Y⁆⁆ = ⁅E X Y m,0⁆ at e
  rw [jac, jac, h m (by omega), zero_lie, zero_lie, lie_zero, sub_zero,
    zero_sub, neg_lie, neg_eq_zero] at e
  exact e

variable (F : Type*) [Field F] [LieAlgebra F L]

/-- Sign the second argument to obtain a backwards difference. -/
def D (X Y : L) (i k : ℕ) : L := (-1:F)^i • ⁅E X Y k,E X Y i⁆

theorem D_zero (X Y : L) (k : ℕ) : D F X Y 0 k = ⁅E X Y k,Y⁆ := by
  rw [D, pow_zero, one_smul, E]

theorem D_step (X Y : L) (i k : ℕ) :
    D F X Y (i+1) k = D F X Y i (k+1) - ⁅D F X Y i k,X⁆ := by
  rw [D, E_step X Y i, jac, pow_succ, mul_neg_one, neg_smul, smul_sub, D,
    E_step X Y k, D, smul_lie]
  abel

theorem D_first (h : Quiet X Y n) {i k : ℕ} (hi : i+k = n) :
    D F X Y i k = ⁅E X Y n,Y⁆ := by
  induction i generalizing k with
  | zero =>
    rw [D_zero, show k = n by omega]
  | succ i ih =>
    have hz : D F X Y i k = 0 := by
      rw [D, quiet_bracket h (show i+k < n by omega), smul_zero]
    rw [D_step, ih (k := k+1) (by omega), hz, zero_lie, sub_zero]

theorem D_second (h : Quiet X Y n) {i k : ℕ} (hi : i+k = n+1) :
    D F X Y i k = ⁅E X Y (n+1),Y⁆ - (i:F) • ⁅⁅E X Y n,Y⁆,X⁆ := by
  induction i generalizing k with
  | zero =>
    rw [D_zero, show k = n+1 by omega, Nat.cast_zero, zero_smul, sub_zero]
  | succ i ih =>
    rw [D_step, ih (k := k+1) (by omega), D_first F h (show i+k = n by omega),
      Nat.cast_succ, add_smul, one_smul]
    abel

/-- Alternation forces an odd index, and on the next diagonal gives the slope. -/
theorem middle (h : Quiet X Y n) (hb : ⁅E X Y n,Y⁆ ≠ 0) :
    n % 2 = 1 ∧ ⁅E X Y (n+1),Y⁆ = (((n+1)/2:ℕ):F) • ⁅⁅E X Y n,Y⁆,X⁆ := by
  have hn : n % 2 = 1 := by
    by_contra he
    have e := D_first F h (show n/2 + n/2 = n by omega)
    rw [D, lie_self, smul_zero] at e
    exact hb e.symm
  refine ⟨hn, sub_eq_zero.mp ?_⟩
  rw [← D_second F h (show (n+1)/2 + (n+1)/2 = n+1 by omega), D, lie_self, smul_zero]

variable {F}

theorem D_third (h : Quiet X Y n) {t : F}
    (hay : ⁅E X Y (n+1),Y⁆ = t • ⁅⁅E X Y n,Y⁆,X⁆)
    (hax : E X Y (n+2) = 0) {i k : ℕ} (hi : i+k = n+2) :
    (2:F) • D F X Y i k =
      ((i:F) * ((i:F)-1-2*t)) • ⁅⁅⁅E X Y n,Y⁆,X⁆,X⁆ := by
  induction i generalizing k with
  | zero =>
    rw [D_zero, show k = n+2 by omega, hax, zero_lie, smul_zero, Nat.cast_zero,
      zero_mul, zero_smul]
  | succ i ih =>
    rw [D_step, smul_sub, ih (k := k+1) (by omega), D_second F h (show i+k = n+1 by omega),
      hay, sub_lie, smul_lie, smul_lie, Nat.cast_succ]
    module

theorem D_fourth (h : Quiet X Y n) {t : F}
    (hay : ⁅E X Y (n+1),Y⁆ = t • ⁅⁅E X Y n,Y⁆,X⁆)
    (hax : E X Y (n+2) = 0) {i k : ℕ} (hi : i+k = n+3) :
    (6:F) • D F X Y i k =
      ((i:F)*((i:F)-1)*(3*t-(i:F)+2)) • ⁅⁅⁅⁅E X Y n,Y⁆,X⁆,X⁆,X⁆ := by
  induction i generalizing k with
  | zero =>
    rw [D_zero, show k = n+3 by omega, E_step X Y (n+2), hax, zero_lie, zero_lie,
      smul_zero, Nat.cast_zero, zero_mul, zero_mul, zero_smul]
  | succ i ih =>
    have e : (6:F) • ⁅D F X Y i k,X⁆ =
        (3:F) • ⁅(2:F) • D F X Y i k,X⁆ := by
      rw [smul_lie]
      module
    rw [D_step, smul_sub, ih (k := k+1) (by omega), e,
      D_third h hay hax (show i+k = n+2 by omega), smul_lie, Nat.cast_succ]
    module

/-- Change the first generator by a multiple of the common centralizer. -/
theorem shear (h : Quiet X Y n) (s : F) (k : ℕ) (hk : k ≤ n) :
    E (X+s • Y) Y k = E X Y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [E_step, ih (by omega), lie_add, lie_smul, h k (by omega), smul_zero, add_zero, E_step]

theorem shear_quiet (h : Quiet X Y n) (s : F) : Quiet (X+s • Y) Y n := by
  intro k hk
  rw [shear h s k hk.le, h k hk]

theorem shear_last (h : Quiet X Y n) (hn : 1 < n) {t : F}
    (hay : ⁅E X Y (n+1),Y⁆ = t • ⁅⁅E X Y n,Y⁆,X⁆) (s : F) :
    E (X+s • Y) Y (n+2) = E X Y (n+2) + (s*(t+1)) • ⁅⁅E X Y n,Y⁆,X⁆ := by
  have e : E (X+s • Y) Y (n+1) = E X Y (n+1) + s • ⁅E X Y n,Y⁆ := by
    rw [E_step, shear h s n le_rfl, lie_add, lie_smul, E_step X Y n]
  rw [E_step _ _ (n+1), e, add_lie, lie_add, lie_smul, smul_lie, lie_add, lie_smul,
    bY h hn, smul_zero, add_zero, hay, E_step X Y (n+1)]
  module

theorem shear_f (h : Quiet X Y n) (hn : 1 < n) (s : F) :
    ⁅⁅E (X+s • Y) Y n,Y⁆,X+s • Y⁆ = ⁅⁅E X Y n,Y⁆,X⁆ := by
  rw [shear h s n le_rfl, lie_add, lie_smul, bY h hn, smul_zero, add_zero]

theorem shear_ay (h : Quiet X Y n) (hn : 1 < n) (s : F) :
    ⁅E (X+s • Y) Y (n+1),Y⁆ = ⁅E X Y (n+1),Y⁆ := by
  rw [E_step, shear h s n le_rfl, lie_add, lie_smul, add_lie, smul_lie,
    bY h hn, smul_zero, add_zero, E_step X Y n]

/-- The two coefficients differ by one. Both identities are needed when t = 2. -/
theorem fY (F : Type*) [Field F] [LieAlgebra F L] (h : Quiet X Y n) (hn : 3 < n) :
    ⁅⁅⁅E X Y n,Y⁆,X⁆,Y⁆ = 0 := by
  have h1 : ⁅⁅Y,X⁆,Y⁆ = 0 := h 1 (by omega)
  have e1 : ⁅E X Y n,⁅⁅Y,X⁆,Y⁆⁆ = 0 := by rw [h1, lie_zero]
  rw [jac, jac, sub_lie, jac ⁅E X Y n,Y⁆ Y X, bY h (by omega),
    zero_lie, ← E_step X Y n] at e1
  have e3 : ⁅E X Y (n-2),⁅E X Y 3,Y⁆⁆ = 0 := by rw [h 3 hn, lie_zero]
  rw [jac, h (n-2) (by omega), zero_lie, sub_zero] at e3
  have h3 : ⁅D F X Y 3 (n-2),Y⁆ = 0 := by rw [D, smul_lie, e3, smul_zero]
  rw [D_second F h (show 3 + (n-2) = n+1 by omega), sub_lie, smul_lie] at h3
  have e : ⁅⁅E X Y (n+1),Y⁆,Y⁆ =
      ⁅⁅⁅E X Y n,Y⁆,X⁆,Y⁆ + ⁅⁅⁅E X Y n,Y⁆,X⁆,Y⁆ := by
    apply sub_eq_zero.mp
    calc
      _ = -(⁅⁅⁅E X Y n,Y⁆,X⁆,Y⁆ - ⁅⁅E X Y (n+1),Y⁆,Y⁆ -
        (0 - ⁅⁅⁅E X Y n,Y⁆,X⁆,Y⁆)) := by abel
      _ = 0 := by rw [e1, neg_zero]
  rw [e, Nat.cast_smul_eq_nsmul, show (3:ℕ) = 1+1+1 from rfl,
    add_smul, add_smul, one_smul] at h3
  exact neg_eq_zero.mp (by
    convert h3 using 1
    abel)

theorem fXY (h : Quiet X Y n) (hn : 3 < n) {t : F} (ht : 2*t ≠ 0)
    (hay : ⁅E X Y (n+1),Y⁆ = t • ⁅⁅E X Y n,Y⁆,X⁆)
    (hax : E X Y (n+2) = 0) :
    ⁅⁅⁅⁅E X Y n,Y⁆,X⁆,X⁆,Y⁆ = 0 := by
  have h1 : ⁅⁅Y,X⁆,Y⁆ = 0 := h 1 (by omega)
  have e : ⁅E X Y (n+1),⁅⁅Y,X⁆,Y⁆⁆ = 0 := by rw [h1, lie_zero]
  rw [jac, jac, jac ⁅E X Y (n+1),Y⁆ Y X, ← E_step X Y (n+1), hax, zero_lie,
    sub_zero, hay] at e
  simp only [smul_lie, fY F h hn, smul_zero, zero_lie] at e
  have h' : (2*t) • ⁅⁅⁅⁅E X Y n,Y⁆,X⁆,X⁆,Y⁆ = 0 := by
    convert e using 1
    module
  exact (smul_eq_zero.mp h').resolve_left ht

theorem last_obstruction (h : Quiet X Y n) {t : F}
    (ht : 2*t = ((n+2:ℕ):F)-1)
    (hay : ⁅E X Y (n+1),Y⁆ = t • ⁅⁅E X Y n,Y⁆,X⁆)
    (hax : E X Y (n+2) = 0)
    (hnz : ⁅⁅⁅⁅E X Y n,Y⁆,X⁆,X⁆,X⁆ ≠ 0) :
    ((n+2:ℕ):F) * (2*t) * (t+1) = 0 := by
  have e := D_fourth h hay hax (show n+2+1 = n+3 by omega)
  rw [D, hax, lie_zero, smul_zero, smul_zero] at e
  have h' := (smul_eq_zero.mp e.symm).resolve_right hnz
  rw [← ht, show 3*t-((n+2:ℕ):F)+2 = t+1 by linear_combination ht] at h'
  exact h'

end Kourovka1490.Diamond
