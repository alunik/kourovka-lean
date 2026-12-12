import Kourovka1489.ActionsExpansion

/-!
# Two right-bracket actions for a gap of length D

Writing N = D - 2, a singleton s steps before the next incoming generator
gives a coefficient in row N + 1 + k of Pascal's triangle. We derive the
coefficient by Jacobi recursion. The two adjacent tests cannot both vanish.
All calculations below concern the original brackets, and allow the arrows
aᵢX and aⱼX to be arbitrary scalar multiples of eᵢ and eⱼ.
-/

namespace Kourovka1489.Weights

open Kourovka1489.Actions

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
variable {p n s r k N : ℕ}

section Coefficients

def coeff (t : F) (n s : ℕ) : F :=
  (-1 : F)^s * ((n.choose s : F)*t - (n.choose (s+1) : F))

theorem coeff_zero (t : F) (n : ℕ) : coeff t n 0 = t - n := by
  simp [coeff]

theorem coeff_diag (t : F) (n : ℕ) : coeff t n n = (-1 : F)^n * t := by
  simp [coeff]

theorem coeff_step (t : F) (n s : ℕ) :
    coeff t (n+1) (s+1) = coeff t n (s+1) - coeff t n s := by
  unfold coeff
  rw [Nat.choose_succ_succ' n s, Nat.choose_succ_succ' n (s+1)]
  push_cast
  rw [pow_succ]
  ring

theorem choose_ne [CharP F p] (hn : n < p) (hs : s ≤ n) :
    (n.choose s : F) ≠ 0 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h := congrArg (fun m : ℕ => (m:F)) (Nat.choose_succ_right_eq n s)
    simp only [Nat.cast_mul] at h
    intro hz
    rw [hz, zero_mul] at h
    exact mul_ne_zero (ih (by omega))
      (nat_ne_zero_of_lt (by omega : 0 < n-s) (by omega : n-s < p)) h.symm

theorem ratio [CharP F p] {t : F} (hn : n < p) (hs : s ≤ n)
    (hz : coeff t n s = 0) : t*((s:F)+1) = (n:F) - s := by
  have h := congrArg (fun m : ℕ => (m:F)) (Nat.choose_succ_right_eq n s)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hs] at h
  have ha := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
    (pow_ne_zero s (neg_ne_zero.mpr (one_ne_zero : (1:F) ≠ 0))))
  apply mul_left_cancel₀ (choose_ne (F := F) hn hs)
  rw [← mul_assoc, ha, h]

/-- Consecutive zero tests would force n+1 to vanish in the field. -/
theorem adjacent_ne [CharP F p] (t : F) (hn : n+1 < p) (hs : s+1 ≤ n) :
    coeff t n s ≠ 0 ∨ coeff t n (s+1) ≠ 0 := by
  by_contra! h
  have h₁ := ratio (by omega : n < p) (by omega : s ≤ n) h.1
  have h₂ := ratio (by omega : n < p) hs h.2
  rw [Nat.cast_add, Nat.cast_one] at h₂
  apply nat_ne_zero_of_lt (F := F) (by omega : 0 < n+1) hn
  rw [Nat.cast_add, Nat.cast_one]
  linear_combination -((s:F)+2)*h₁ + ((s:F)+1)*h₂

end Coefficients

section Chain

theorem chain_head (X z : L) (r : ℕ) :
    chain X z (r+1) = chain X ⁅z,X⁆ r := by
  rw [Nat.add_comm r, chain_add]
  rfl

theorem chain_ne {X z : L} (hne : chain X z N ≠ 0) (hr : r ≤ N) :
    chain X z r ≠ 0 := by
  intro hz
  apply hne
  rw [← Nat.add_sub_of_le hr, chain_add, hz, chain_zero]

/-- All placements of Y lie in the zero part of the string. -/
theorem kill_chain {X Y z : L} (h : ∀ q ≤ n, ⁅chain X z q,Y⁆ = 0) :
    ⁅z,chain X Y n⁆ = 0 := by
  induction n generalizing z with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [chain, right_commutator, ih (fun q hq => h q (by omega)), zero_lie]
    rw [ih (z := ⁅z,X⁆) (by
      intro q hq
      rw [← chain_head]
      exact h (q+1) (by omega)), sub_zero]

/-- Only the initial placement of Y can contribute. -/
theorem head_chain {X Y z : L} (h : ∀ q < n, ⁅chain X ⁅z,X⁆ q,Y⁆ = 0) :
    ⁅z,chain X Y n⁆ = chain X ⁅z,Y⁆ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chain, right_commutator, ih (fun q hq => h q (by omega)),
      kill_chain (z := ⁅z,X⁆) (fun q hq => h q (by omega)), sub_zero, chain]

end Chain

/-- The transition data for two consecutive doubles. The vector a₀ is
the first incoming X-generator, e is the first singleton after that double,
and f is the first singleton after the next double. -/
structure Window (F L : Type*) [Field F] [LieRing L] [LieAlgebra F L] (N : ℕ) where
  X : L
  Y : L
  a₀ : L
  e : L
  f : L
  α : F
  β : F
  t : F
  t_ne : t ≠ 0
  a₀X : ⁅a₀,X⁆ = α • e
  a₀Y : ⁅a₀,Y⁆ = e
  left : ∀ q < N, ⁅chain X e q,Y⁆ = 0
  aX : ⁅⁅chain X e N,X⁆,X⁆ = β • f
  aY : ⁅⁅chain X e N,X⁆,Y⁆ = f
  bX : ⁅⁅chain X e N,Y⁆,X⁆ = t • f
  bY : ⁅⁅chain X e N,Y⁆,Y⁆ = 0
  right : ∀ q < N, ⁅chain X f q,Y⁆ = 0
  last_ne : chain X f N ≠ 0

namespace Window

variable (B : Window F L N)

def u : L := chain B.X B.e N
def a : L := ⁅B.u,B.X⁆
def b : L := ⁅B.u,B.Y⁆
def z (s : ℕ) : L := chain B.X B.e (N-s)

theorem z_zero : B.z 0 = B.u := rfl

theorem zX (hs : s < N) : ⁅B.z (s+1),B.X⁆ = B.z s := by
  unfold z
  rw [show N-s = N-(s+1)+1 by omega]
  rfl

theorem zY (hs : s < N) : ⁅B.z (s+1),B.Y⁆ = 0 :=
  B.left _ (by omega)

/-- The terminal placement, where the action lands at the double. -/
theorem at_double (hs : s ≤ N) :
    ⁅B.z s,chain B.X B.Y s⁆ = ((-1:F)^s) • B.b := by
  induction s with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ s ih =>
    have hz : ⁅B.z (s+1),chain B.X B.Y s⁆ = 0 := by
      apply kill_chain
      intro q hq
      unfold z
      rw [← chain_add]
      exact B.left _ (by omega)
    rw [chain, right_commutator, hz, zero_lie, zero_sub, B.zX (by omega),
      ih (by omega), pow_succ, mul_neg_one, neg_smul]

theorem at_a (hr : r ≤ N) :
    ⁅B.a,chain B.X B.Y r⁆ = chain B.X B.f r := by
  have ha : ⁅B.a,B.X⁆ = B.β • B.f := B.aX
  have hy : ⁅B.a,B.Y⁆ = B.f := B.aY
  rw [head_chain, hy]
  intro q hq
  rw [ha, chain_smul, smul_lie, B.right q (by omega), smul_zero]

theorem at_u (hr : r ≤ N) :
    ⁅B.u,chain B.X B.Y (r+1)⁆ = coeff B.t (r+1) 0 • chain B.X B.f r := by
  have hb : ⁅⁅B.u,B.Y⁆, B.X⁆ = B.t • B.f := B.bX
  induction r with
  | zero =>
    change ⁅B.u,⁅B.Y,B.X⁆⁆ = coeff B.t 1 0 • B.f
    have ha : ⁅⁅B.u,B.X⁆, B.Y⁆ = B.f := B.aY
    rw [right_commutator, hb, ha, coeff_zero, Nat.cast_one, sub_smul, one_smul]
  | succ r ih =>
    have ha : ⁅⁅B.u,B.X⁆, chain B.X B.Y (r+1)⁆ = chain B.X B.f (r+1) := B.at_a hr
    rw [chain, right_commutator, ih (by omega), smul_lie, ha, coeff_zero, coeff_zero,
      Nat.cast_add (r+1) 1, Nat.cast_one, ← sub_sub]
    rw [sub_smul _ (1:F), one_smul]
    rfl

/-- Single-Y action on every available pair of singleton source and target. -/
theorem at_singleton (hs : s ≤ N) (hr : r ≤ N) :
    ⁅B.z s,chain B.X B.Y (s+r+1)⁆ =
      coeff B.t (s+r+1) s • chain B.X B.f r := by
  induction s generalizing r with
  | zero =>
    rw [zero_add, B.z_zero]
    exact B.at_u hr
  | succ s ih =>
    induction r with
    | zero =>
      rw [Nat.add_zero, chain, chain, right_commutator, B.at_double hs, smul_lie,
        B.zX (by omega), ih (r := 0) (by omega) (by omega), coeff_step B.t (s+1) s,
        coeff_diag]
      have hb : ⁅B.b,B.X⁆ = B.t • B.f := B.bX
      rw [hb, smul_smul, sub_smul]
      rfl
    | succ r ir =>
      rw [show s.succ+r.succ+1 = s.succ+r+1+1 by omega, chain, right_commutator,
        ir (by omega), smul_lie, B.zX (by omega)]
      rw [show s.succ+r+1 = s+r.succ+1 by omega, ih (by omega) hr,
        coeff_step B.t (s+r.succ+1) s, sub_smul]
      rfl

end Window

end Kourovka1489.Weights
