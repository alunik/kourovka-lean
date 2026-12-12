import Kourovka1489.Weights

/-!
# Separation of the two actions

The single-Y word has a nonzero value at one of two singleton tests.
The double-Y word vanishes at each of those tests and is nonzero on a₀.
These exact equalities suffice even when the ambient Lie algebra has no
specified weight grading.
-/

namespace Kourovka1489.Weights

open Kourovka1489.Actions

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
variable {p n s r k N : ℕ}

namespace Window

variable (B : Window F L N)

def H : L := ⁅chain B.X B.Y N,B.Y⁆
def single (k : ℕ) : L := chain B.X B.Y (N+1+k)
def double (k : ℕ) : L := chain B.X B.H k

theorem at_b : ⁅B.b,chain B.X B.Y N⁆ = 0 := by
  have hb : ⁅B.b,B.X⁆ = B.t • B.f := B.bX
  have hy : ⁅B.b,B.Y⁆ = 0 := B.bY
  rw [head_chain, hy, chain_zero]
  intro q hq
  rw [hb, chain_smul, smul_lie, B.right _ hq, smul_zero]

theorem zH (hs : s ≤ N) : ⁅B.z s,B.H⁆ = 0 := by
  have hb : ⁅B.b,B.Y⁆ = 0 := B.bY
  have h : ⁅⁅B.z s,B.Y⁆,chain B.X B.Y N⁆ = 0 := by
    cases s with
    | zero => exact B.at_b
    | succ s => rw [B.zY (by omega), zero_lie]
  rw [H, right_commutator, h, sub_zero]
  rcases hs.eq_or_lt with he | hl
  · subst s
    rw [B.at_double le_rfl, smul_lie, hb, smul_zero]
  · have hh := B.at_singleton hs (r := N-s-1) (by omega)
    rw [show s+(N-s-1)+1 = N by omega] at hh
    rw [hh, smul_lie, B.right _ (by omega), smul_zero]

theorem a₀H (hodd : Odd N) : ⁅B.a₀,B.H⁆ = (2:F) • B.b := by
  have h : ⁅B.a₀,chain B.X B.Y N⁆ = B.u := by
    rw [head_chain, B.a₀Y]
    · rfl
    intro q hq
    rw [B.a₀X, chain_smul, smul_lie, B.left _ hq, smul_zero]
  have he : B.z N = B.e := by rw [z, Nat.sub_self]; rfl
  have h' : ⁅B.e,chain B.X B.Y N⁆ = -B.b := by
    rw [← he, B.at_double le_rfl, hodd.neg_one_pow, neg_one_smul]
  rw [H, right_commutator, h, B.a₀Y, h', sub_neg_eq_add, two_smul]
  rfl

theorem z_double (hs : s ≤ N) (hk : k ≤ s) : ⁅B.z s,B.double k⁆ = 0 := by
  apply kill_chain
  intro q hq
  have h : chain B.X (B.z s) q = B.z (s-q) := by
    unfold z
    rw [← chain_add, show N-s+q = N-(s-q) by omega]
  rw [h, B.zH (by omega)]

theorem a₀_double (hodd : Odd N) (hk : k ≤ N) :
    ⁅B.a₀,B.double k⁆ = (2:F) • chain B.X B.b k := by
  rw [double, head_chain, B.a₀H hodd, chain_smul]
  intro q hq
  have h : chain B.X B.e q = B.z (N-q) := by
    rw [z, show N-(N-q) = q by omega]
  rw [B.a₀X, chain_smul, smul_lie, h, B.zH (by omega), smul_zero]

theorem double_ne (hodd : Odd N) (h₂ : (2:F) ≠ 0) (hk : k ≤ N) :
    B.double k ≠ 0 := by
  have hb : ⁅B.b,B.X⁆ = B.t • B.f := B.bX
  have hend : chain B.X B.b (N+1) ≠ 0 := by
    rw [chain_head, hb, chain_smul]
    exact smul_ne_zero B.t_ne B.last_ne
  intro hz
  apply smul_ne_zero h₂ (chain_ne hend (show k ≤ N+1 by omega))
  rw [← B.a₀_double hodd hk, hz, lie_zero]

theorem single_ne_at (hs : s ≤ N) (hr : r ≤ N) (he : s+r = N+k)
    (hc : coeff B.t (N+1+k) s ≠ 0) : ⁅B.z s,B.single k⁆ ≠ 0 := by
  have h := B.at_singleton hs hr
  rw [show s+r+1 = N+1+k by omega] at h
  rw [single, h]
  exact smul_ne_zero hc (chain_ne B.last_ne hr)

/-- Separation of the lowest two weights by a singleton test. -/
theorem separation [CharP F p] (hk : k < N) (hp : N+2+k < p) :
    ∃ z : L, ⁅z,B.single k⁆ ≠ 0 ∧ ⁅z,B.double k⁆ = 0 := by
  rcases adjacent_ne B.t (n := N+1+k) (s := k) (by omega : N+1+k+1 < p)
      (by omega) with hc | hc
  · exact ⟨B.z k, B.single_ne_at hk.le (r := N) le_rfl (by omega) hc,
      B.z_double hk.le le_rfl⟩
  · exact ⟨B.z (k+1), B.single_ne_at hk (r := N-1) (by omega) (by omega) hc,
      B.z_double hk (by omega)⟩

theorem finrank_ge_two_of_mem [CharP F p] (W : Submodule F L) [Module.Finite F W]
    (hodd : Odd N) (hk : k < N) (hp : N+2+k < p)
    (hs : B.single k ∈ W) (hd : B.double k ∈ W) :
    2 ≤ Module.finrank F W := by
  have h₂ : (2:F) ≠ 0 := by
    simpa using nat_ne_zero_of_lt (F := F) (by decide : 0 < 2) (by omega : 2 < p)
  obtain ⟨z,hn,hz⟩ := B.separation hk hp
  let S : W := ⟨B.single k,hs⟩
  let T : W := ⟨B.double k,hd⟩
  have hi : LinearIndependent F ![S,T] := by
    apply linearIndependent_fin2.mpr
    change T ≠ 0 ∧ ∀ c : F, c • T ≠ S
    constructor
    · intro h
      exact B.double_ne hodd h₂ hk.le (congrArg (fun w : W => (w:L)) h)
    · intro c h
      have he : c • B.double k = B.single k := congrArg (fun w : W => (w:L)) h
      exact hn (by rw [← he, lie_smul, hz, smul_zero])
  simpa using hi.fintype_card_le_finrank

end Window

/-- A family of homogeneous pieces. Inclusion of brackets suffices. -/
def Homogeneous (W : ℕ → Submodule F L) : Prop :=
  ∀ {m n : ℕ} {x y : L}, x ∈ W m → y ∈ W n → ⁅x,y⁆ ∈ W (m+n)

theorem Homogeneous.chain_mem {W : ℕ → Submodule F L} (h : Homogeneous W)
    {x z : L} {d : ℕ} (hx : x ∈ W 1) (hz : z ∈ W d) (r : ℕ) :
    chain x z r ∈ W (d+r) := by
  induction r with
  | zero => exact hz
  | succ r ih => exact h (m := d+r) (n := 1) ih hx

/-- In all degrees D+k in the indicated range the two words are independent. -/
theorem Window.finrank_ge_two [CharP F p] (B : Window F L N)
    {W : ℕ → Submodule F L} [Module.Finite F (W (N+2+k))]
    (h : Homogeneous W) (hx : B.X ∈ W 1) (hy : B.Y ∈ W 1)
    (hodd : Odd N) (hk : k < N) (hp : N+2+k < p) :
    2 ≤ Module.finrank F (W (N+2+k)) := by
  apply B.finrank_ge_two_of_mem _ hodd hk hp
  · have hs := h.chain_mem hx hy (N+1+k)
    rw [show 1+(N+1+k) = N+2+k by omega] at hs
    exact hs
  · have hd := h.chain_mem hx (h (h.chain_mem hx hy N) hy) k
    rw [show 1+N+1+k = N+2+k by omega] at hd
    exact hd

end Kourovka1489.Weights
