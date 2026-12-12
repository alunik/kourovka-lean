import Kourovka1489.WeightsRank

/-!
# The extra action at degree D+2

A second commutator K with two copies of Y vanishes at the same low test
as the first double-Y action. Exact evaluations of the two actions on
the incoming double and its two predecessors give the coefficient rows.
-/

namespace Kourovka1489.Weights

open Kourovka1489.Actions

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L] {p N s : ℕ}

namespace Window

variable (B : Window F L N)

def d : L := ⁅B.Y,B.X⁆
def K : L := ⁅B.single 0,B.d⁆

theorem f_ne : B.f ≠ 0 := chain_ne B.last_ne (Nat.zero_le _)

theorem b_ne : B.b ≠ 0 := by
  have h : ⁅B.b,B.X⁆ = B.t • B.f := B.bX
  intro hz
  exact smul_ne_zero B.t_ne B.f_ne (by rw [← h, hz, zero_lie])

theorem fX_ne (hn : 1 ≤ N) : ⁅B.f,B.X⁆ ≠ 0 := chain_ne B.last_ne hn

theorem a_d (hn : 1 ≤ N) : ⁅B.a,B.d⁆ = ⁅B.f,B.X⁆ := by
  have h : ⁅B.a,B.X⁆ = B.β • B.f := B.aX
  have hy : ⁅B.a,B.Y⁆ = B.f := B.aY
  have hf : ⁅B.f,B.Y⁆ = 0 := B.right 0 hn
  rw [d, right_commutator, hy, h, smul_lie, hf, smul_zero, sub_zero]

theorem u_d : ⁅B.u,B.d⁆ = (B.t-1) • B.f := by
  have h : ⁅⁅B.u,B.Y⁆,B.X⁆ = B.t • B.f := B.bX
  have hy : ⁅⁅B.u,B.X⁆,B.Y⁆ = B.f := B.aY
  rw [d, right_commutator, h, hy, sub_smul, one_smul]

theorem v_d (hn : 1 ≤ N) : ⁅B.z 1,B.d⁆ = -B.b := by
  rw [d, right_commutator, B.zY hn, zero_lie, zero_sub, B.zX hn, B.z_zero]
  rfl

theorem b_d (hn : 1 ≤ N) : ⁅B.b,B.d⁆ = 0 := by
  have h : ⁅B.b,B.X⁆ = B.t • B.f := B.bX
  have hy : ⁅B.b,B.Y⁆ = 0 := B.bY
  have hf : ⁅B.f,B.Y⁆ = 0 := B.right 0 hn
  rw [d, right_commutator, hy, h, zero_lie, smul_lie, hf, smul_zero, sub_zero]

theorem e_h (hodd : Odd N) : ⁅B.e,chain B.X B.Y N⁆ = -B.b := by
  have he : B.z N = B.e := by rw [z, Nat.sub_self]; rfl
  rw [← he, B.at_double le_rfl, hodd.neg_one_pow, neg_one_smul]

/-- The extra multiple of b disappears upon application of d. -/
theorem a₀_single (hodd : Odd N) : ⁅B.a₀,B.single 0⁆ = B.a + B.α • B.b := by
  have h : ⁅B.a₀,chain B.X B.Y N⁆ = B.u := by
    rw [head_chain, B.a₀Y]
    · rfl
    intro q hq
    rw [B.a₀X, chain_smul, smul_lie, B.left _ hq, smul_zero]
  change ⁅B.a₀,⁅chain B.X B.Y N,B.X⁆⁆ = _
  rw [right_commutator, h, B.a₀X, smul_lie, B.e_h hodd, smul_neg, sub_neg_eq_add]
  rfl

theorem u_single :
    ⁅B.u,B.single 0⁆ = (B.t-((N:F)+1)) • chain B.X B.f N := by
  have h := B.at_u (r := N) le_rfl
  rw [coeff_zero, Nat.cast_add, Nat.cast_one] at h
  exact h

theorem v_single (hn : 1 ≤ N) :
    ⁅B.z 1,B.single 0⁆ =
      (((N+1).choose 2:F) - ((N:F)+1)*B.t) • chain B.X B.f (N-1) := by
  have h := B.at_singleton hn (r := N-1) (by omega)
  rw [show 1+(N-1)+1 = N+1 by omega, coeff, pow_one, Nat.choose_one_right,
    Nat.cast_add, Nat.cast_one, neg_one_mul, neg_sub] at h
  exact h

theorem e_single (hodd : Odd N) :
    ⁅B.e,B.single 0⁆ = (1 - ((N:F)+1)*B.t) • B.f := by
  have h := B.at_singleton (s := N) le_rfl (r := 0) (by omega)
  have he : B.z N = B.e := by rw [z, Nat.sub_self]; rfl
  rw [he, Nat.add_zero, coeff, hodd.neg_one_pow, Nat.choose_symm_add,
    Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_add, Nat.cast_one,
    neg_one_mul, neg_sub] at h
  exact h

theorem eX_single (hn : 1 ≤ N) (hodd : Odd N) :
    ⁅⁅B.e,B.X⁆,B.single 0⁆ =
      (((N+1).choose 2:F)*B.t - ((N:F)+1)) • ⁅B.f,B.X⁆ := by
  have h := B.at_singleton (s := N-1) (by omega) hn
  have he : B.z (N-1) = ⁅B.e,B.X⁆ := by rw [z, show N-(N-1) = 1 by omega]; rfl
  have heven : Even (N-1) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp hodd; omega)
  rw [he, Nat.sub_add_cancel hn, coeff, heven.neg_one_pow, one_mul,
    Nat.choose_symm_of_eq_add (show N+1 = N-1+2 by omega), Nat.sub_add_cancel hn,
    Nat.choose_symm_add, Nat.choose_one_right, Nat.cast_add, Nat.cast_one] at h
  exact h

/-- The K row vanishes on the singleton tests two or more steps before u. -/
theorem zK (hs : 2 ≤ s) (hle : s ≤ N) : ⁅B.z s,B.K⁆ = 0 := by
  have hz : ⁅B.z s,B.d⁆ = 0 := by
    obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le hs
    rw [show s = q+1+1 by omega, d, right_commutator, B.zY (by omega), zero_lie,
      B.zX (by omega), B.zY (by omega), sub_zero]
  have h := B.at_singleton hle (r := N-s) (by omega)
  rw [Nat.add_sub_of_le hle] at h
  have hd : ⁅chain B.X B.f (N-s),B.d⁆ = 0 := by
    have hy : ⁅⁅chain B.X B.f (N-s),B.X⁆,B.Y⁆ = 0 := B.right (N-s+1) (by omega)
    rw [d, right_commutator, B.right _ (by omega), zero_lie, hy, sub_zero]
  rw [K, right_commutator, hz, zero_lie, sub_zero, single, Nat.add_zero, h, smul_lie,
    hd, smul_zero]

theorem triple_test [CharP F p] (hn : 3 ≤ N) (hp : N+4 < p) :
    ∃ z : L, ⁅z,B.single 2⁆ ≠ 0 ∧ ⁅z,B.double 2⁆ = 0 ∧ ⁅z,B.K⁆ = 0 := by
  rcases adjacent_ne B.t (n := N+1+2) (s := 2) (by omega : N+1+2+1 < p)
      (by omega) with hc | hc
  · exact ⟨B.z 2, B.single_ne_at (by omega) (r := N) le_rfl (by omega) hc,
      B.z_double (by omega) le_rfl, B.zK le_rfl (by omega)⟩
  · exact ⟨B.z 3, B.single_ne_at hn (r := N-1) (by omega) (by omega) hc,
      B.z_double hn (by omega), B.zK (by omega) hn⟩

end Window

/-- The next window continues the same two strings, with common generators. -/
structure Linked (A B : Window F L N) : Prop where
  x : A.X = B.X
  y : A.Y = B.Y
  link : A.f = B.e
  incoming : A.a = B.a₀

namespace Linked

variable {A B : Window F L N} (P : Linked A B)

include P

theorem H_eq : A.H = B.H := by rw [Window.H, Window.H, P.x, P.y]

theorem d_eq : A.d = B.d := by rw [Window.d, Window.d, P.x, P.y]

theorem single_eq (k : ℕ) : A.single k = B.single k := by
  rw [Window.single, Window.single, P.x, P.y]

theorem double_eq (k : ℕ) : A.double k = B.double k := by
  rw [Window.double, Window.double, P.x, P.H_eq]

theorem b_single (hodd : Odd N) : ⁅A.b,A.single 0⁆ = A.t • B.b := by
  have hb : ⁅A.b,A.X⁆ = A.t • A.f := A.bX
  change ⁅A.b,⁅chain A.X A.Y N,A.X⁆⁆ = _
  rw [right_commutator, A.at_b, zero_lie, hb, smul_lie, P.link, P.x, P.y,
    B.e_h hodd, smul_neg, zero_sub, neg_neg]

theorem aH (hodd : Odd N) : ⁅A.a,A.H⁆ = (2:F) • B.b := by
  rw [P.incoming, P.H_eq, B.a₀H hodd]

theorem aHX (hn : 1 ≤ N) (hodd : Odd N) :
    ⁅A.a,⁅A.H,A.X⁆⁆ = (2*B.t) • B.f := by
  have hb : ⁅B.b,B.X⁆ = B.t • B.f := B.bX
  change ⁅A.a,A.double 1⁆ = _
  rw [P.incoming, P.double_eq, B.a₀_double hodd hn]
  change (2:F) • ⁅B.b,B.X⁆ = _
  rw [hb, smul_smul]

theorem uHX (hodd : Odd N) : ⁅A.u,⁅A.H,A.X⁆⁆ = -((2:F) • B.b) := by
  have hu : ⁅A.u,A.H⁆ = 0 := A.zH (Nat.zero_le _)
  rw [right_commutator, hu, zero_lie, zero_sub]
  exact congrArg Neg.neg (P.aH hodd)

theorem aR (hn : 2 ≤ N) (hodd : Odd N) :
    ⁅A.a,A.double 2⁆ = (2*B.t) • ⁅B.f,B.X⁆ := by
  have hb : ⁅B.b,B.X⁆ = B.t • B.f := B.bX
  rw [P.incoming, P.double_eq, B.a₀_double hodd hn]
  change (2:F) • ⁅⁅B.b,B.X⁆,B.X⁆ = _
  rw [hb, smul_lie, smul_smul]

theorem uR (hn : 1 ≤ N) (hodd : Odd N) :
    ⁅A.u,A.double 2⁆ = (-4*B.t) • B.f := by
  have hb : ⁅B.b,B.X⁆ = B.t • B.f := B.bX
  have ha : ⁅⁅A.u,A.X⁆,⁅A.H,A.X⁆⁆ = (2*B.t) • B.f := P.aHX hn hodd
  change ⁅A.u,⁅⁅A.H,A.X⁆,A.X⁆⁆ = _
  rw [right_commutator, P.uHX hodd, ha, P.x, neg_lie, smul_lie, hb, smul_smul,
    ← neg_smul, ← sub_smul]
  congr 1
  ring

theorem vR (hn : 1 ≤ N) (hodd : Odd N) :
    ⁅A.z 1,A.double 2⁆ = (2:F) • B.b := by
  have hv : ⁅A.z 1,⁅A.H,A.X⁆⁆ = 0 := A.z_double hn le_rfl
  change ⁅A.z 1,⁅⁅A.H,A.X⁆,A.X⁆⁆ = _
  rw [right_commutator, hv, zero_lie, A.zX hn, A.z_zero, P.uHX hodd, zero_sub, neg_neg]

theorem aK (hn : 1 ≤ N) (hodd : Odd N) :
    ⁅A.a,A.K⁆ = (((N:F)+2)-((N+1).choose 2:F)*B.t) • ⁅B.f,B.X⁆ := by
  rw [Window.K, right_commutator, A.a_d hn, P.incoming, P.link, P.single_eq, P.d_eq,
    P.x, B.a₀_single hodd, add_lie, smul_lie, B.b_d hn, smul_zero, add_zero,
    B.a_d hn, B.eX_single hn hodd]
  rw [show ((N:F)+2)-((N+1).choose 2:F)*B.t =
      1-(((N+1).choose 2:F)*B.t-((N:F)+1)) by ring, sub_smul (1:F), one_smul]

theorem uK (hodd : Odd N) :
    ⁅A.u,A.K⁆ = (((N:F)+2)*A.t*B.t+((N:F)+2)-2*A.t-2*((N:F)+1)*B.t) • B.f := by
  have hu : ⁅A.u,A.single 0⁆ = (A.t-((N:F)+1)) • B.u := by
    rw [A.u_single, P.x, P.link]
    rfl
  rw [Window.K, right_commutator, hu, A.u_d, smul_lie, smul_lie, P.d_eq, P.link,
    P.single_eq, B.u_d, B.e_single hodd, smul_smul, smul_smul, ← sub_smul]
  congr 1
  ring

theorem vK (hn : 1 ≤ N) (hodd : Odd N) :
    ⁅A.z 1,A.K⁆ = (((N:F)+2)*A.t-((N+1).choose 2:F)) • B.b := by
  have hv : ⁅A.z 1,A.single 0⁆ =
      (((N+1).choose 2:F)-((N:F)+1)*A.t) • B.z 1 := by
    rw [A.v_single hn, P.x, P.link]
    rfl
  rw [Window.K, right_commutator, hv, A.v_d hn, smul_lie, neg_lie, P.b_single hodd,
    P.d_eq, B.v_d hn, smul_neg, ← neg_smul, ← neg_smul, ← sub_smul]
  congr 1
  ring

end Linked

end Kourovka1489.Weights
