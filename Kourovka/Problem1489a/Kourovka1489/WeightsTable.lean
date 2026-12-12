import Kourovka1489.WeightsRows
import Kourovka1489.WeightsPaid

/-!
# Exclusion of three linked windows

The actual Lie brackets give all three rows and an evaluation separating
the single-Y row from both double-Y rows. The resulting dimension
obstruction handles the bounded gaps. The paid-step calculation handles
larger gaps for the same bound on characteristic.
-/

namespace Kourovka1489.Weights

open Kourovka1489.Actions

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
variable {p N : ℕ} [CharP F p] {A B C : Window F L N} {W : ℕ → Submodule F L}

theorem Linked.table (P : Linked A B) (h : Homogeneous W)
    (hx : A.X ∈ W 1) (hy : A.Y ∈ W 1)
    (hn : 3 ≤ N) (hodd : Odd N) (hp : N+4 < p) :
    Nonempty (DegreeTable F (W (N+4)) ((N:F)+2) ((N+1).choose 2:F) A.t B.t) := by
  have hn₁ : 1 ≤ N := by omega
  have hn₂ : 2 ≤ N := by omega
  have hs : A.single 2 ∈ W (N+4) := by
    have hm := h.chain_mem hx hy (N+1+2)
    rw [show 1+(N+1+2) = N+4 by omega] at hm
    exact hm
  have hr : A.double 2 ∈ W (N+4) := by
    have hm := h.chain_mem hx (h (h.chain_mem hx hy N) hy) 2
    rw [show 1+N+1+2 = N+4 by omega] at hm
    exact hm
  have hk : A.K ∈ W (N+4) := by
    have hm := h (h.chain_mem hx hy (N+1+0)) (h hy hx)
    rw [show 1+(N+1+0)+(1+1) = N+4 by omega] at hm
    exact hm
  obtain ⟨z,h₁,h₂,h₃⟩ := A.triple_test hn hp
  obtain ⟨low,hlo⟩ := Module.Projective.exists_dual_ne_zero F h₁
  obtain ⟨fa,ha⟩ := Module.Projective.exists_dual_eq_one F (B.fX_ne hn₁)
  obtain ⟨fu,hu⟩ := Module.Projective.exists_dual_eq_one F B.f_ne
  obtain ⟨fv,hv⟩ := Module.Projective.exists_dual_eq_one F B.b_ne
  refine ⟨{
    low := DegreeActions.evaluate _ z low
    atA := DegreeActions.evaluate _ A.a fa
    atU := DegreeActions.evaluate _ A.u fu
    atV := DegreeActions.evaluate _ (A.z 1) fv
    first := ⟨A.single 2,hs⟩
    R := ⟨A.double 2,hr⟩
    K := ⟨A.K,hk⟩
    low_first := hlo
    low_R := ?_
    low_K := ?_
    R_a := ?_
    R_u := ?_
    R_v := ?_
    K_a := ?_
    K_u := ?_
    K_v := ?_
  }⟩
  · simp only [DegreeActions.evaluate_apply, h₂, map_zero]
  · simp only [DegreeActions.evaluate_apply, h₃, map_zero]
  · simp only [DegreeActions.evaluate_apply, P.aR hn₂ hodd, map_smul, ha, smul_eq_mul, mul_one]
  · simp only [DegreeActions.evaluate_apply, P.uR hn₁ hodd, map_smul, hu, smul_eq_mul, mul_one]
  · simp only [DegreeActions.evaluate_apply, P.vR hn₁ hodd, map_smul, hv, smul_eq_mul, mul_one]
  · simp only [DegreeActions.evaluate_apply, P.aK hn₁ hodd, map_smul, ha, smul_eq_mul, mul_one]
  · simp only [DegreeActions.evaluate_apply, P.uK hodd, map_smul, hu, smul_eq_mul, mul_one]
    congr 1
    ring
  · simp only [DegreeActions.evaluate_apply, P.vK hn₁ hodd, map_smul, hv, smul_eq_mul, mul_one]

/-- The bounded-gap obstruction in Lie degree D+2 = N+4. -/
theorem no_linked_windows [Module.Finite F (W (N+4))]
    (P : Linked A B) (Q : Linked B C)
    (h : Homogeneous W) (hx : A.X ∈ W 1) (hy : A.Y ∈ W 1)
    (hn : 3 ≤ N) (hodd : Odd N) (hp : (N+4)^2 < p)
    (hdim : Module.finrank F (W (N+4)) ≤ 2) : False := by
  have hp' : N+4 < p := by nlinarith
  obtain ⟨T⟩ := P.table h hx hy hn hodd hp'
  obtain ⟨U⟩ := Q.table h (P.x ▸ hx) (P.y ▸ hy) hn hodd hp'
  have he : ((N+2:ℕ):F) = (N:F)+2 := by push_cast; rfl
  rw [← he, ← show N+2-1 = N+1 by omega] at T U
  exact no_two_binomial_tables (D := N+2) hdim (by omega) hp T U

universe u

/-- Exclude the whole range 5 ≤ D ≤ p/2 at once. The three linked windows
use the two intervening interior pairs of the five indicated doubles. -/
theorem no_repeated (G : Type u) [Group G] [Finite G]
    {D a : ℕ} {f : ℕ → ℕ} (hp : p.Prime) (hG : IsPGroup p G)
    (hf : Profile G p f) (hend : f (Group.nilpotencyClass G) = a)
    {A B C : Window F L (D-2)} (P : Linked A B) (Q : Linked B C)
    [∀ n, Module.Finite F (W n)] (h : Homogeneous W) (hx : A.X ∈ W 1) (hy : A.Y ∈ W 1)
    (hdim : ∀ i, Module.finrank F (W (i+1)) ≤ width G p i)
    (hodd : D % 2 = 1) (hD : 5 ≤ D) (hle : 2*D ≤ p) (ha : (a+4)^2 < p)
    (hw₀ : width G p 0 = 2) (hs : ∀ i, 1 ≤ i → i < D-1 → width G p i = 1)
    (hwidth : ∀ i, 1 ≤ i → i < p → width G p i ≤ 2) : False := by
  by_cases hbig : a+3 ≤ D
  · exact no_large_gap G hp hG hf hend A h hx hy hdim hodd hbig (by omega) hw₀ hs hwidth
  · have hchar := (Nat.pow_le_pow_left (show D-2+4 ≤ a+4 by omega) 2).trans_lt ha
    have ho : Odd (D-2) := Nat.odd_iff.mpr (by omega)
    apply no_linked_windows P Q h hx hy (by omega) ho hchar
    rw [show D-2+4 = (D+1)+1 by omega]
    exact (hdim _).trans (hwidth _ (by omega) (by omega))

end Kourovka1489.Weights
