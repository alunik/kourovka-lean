import Kourovka1489.WeightsRun
import Kourovka1489.GradedFusionWeights

/-!
# Repeated gaps in the actual lower central series
-/

namespace Kourovka1489.Weights

open Finset

universe u

variable (G : Type u) [Group G] [Finite G] {p a b D i : ℕ} {f : ℕ → ℕ}

private theorem self_smul {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (z : L) (c : F) : ⁅z,c • z⁆ = 0 := by rw [lie_smul, lie_self, smul_zero]

set_option maxHeartbeats 1200000 in
/-- In degree one a single nonzero bracket already forces rank at least two. -/
theorem first_rank [Fact p.Prime] (hG : IsPGroup p G) (hw : width G p 1 = 1) :
    2 ≤ Module.finrank (ZMod p) (Graded.W G p 1) := by
  let : ∀ n, Module.Finite (ZMod p) (Graded.W G p n) := Graded.finite_grades hG
  obtain ⟨z,hz,x,hx,hne⟩ := Graded.active_of_singleton (i := 0) hG hw
  by_contra! h
  have hz₀ : z ≠ 0 := fun e => hne (by rw [e, zero_lie])
  obtain ⟨c,hc⟩ := multiple (show Module.finrank (ZMod p) (Graded.W G p 1) ≤ 1 by omega)
    hx hz hz₀
  exact hne (by rw [hc]; exact self_smul z c)

set_option maxHeartbeats 3000000 in
/-- Five free doubles at spacing D are excluded, including a possible
initial double in degree one. All bracket assertions come from the group. -/
theorem no_repeated_group (hp : p.Prime) (hG : IsPGroup p G)
    (hf : Profile G p f) (hend : f (Group.nilpotencyClass G) = a)
    (hD : 5 ≤ D) (hle : 2*D ≤ p) (ha : (a+4)^2 < p)
    (hw₀ : width G p 0 = 2) (hi : ∀ j, 1 ≤ j → j < D-1 → width G p j = 1)
    (hwidth : ∀ j, 1 ≤ j → j < p → width G p j ≤ 2)
    (hb : ∀ k ≤ 4, i+k*D ∈ doublesAt G p f b)
    (hs : ∀ k ≤ 3, ∀ q ≤ D-2, width G p (i+k*D+1+q) = 1) :
    False := by
  let : Fact p.Prime := ⟨hp⟩
  let : ∀ n, Module.Finite (ZMod p) (Graded.W G p n) := Graded.finite_grades hG
  refine no_repeated_fusion (F := ZMod p) (L := Graded.ModLie G p) (W := Graded.W G p)
    G hp hG hf hend (Graded.homogeneous G p) (Graded.finrank_le_width hG)
    hD hle ha hw₀ hi hwidth hb hs ?_ ?_ ?_ ?_
  · intro k hk
    by_cases hh : 1 ≤ i+k*D
    · exact (Graded.finrank_free_double hG hf hh (hb k hk)).ge
    · rw [show i+k*D = 0 by omega]
      exact first_rank G hG (hi 1 le_rfl (by omega))
  · intro k hk
    by_cases hh : 1 ≤ i+k*D
    · exact Graded.cover_free_double hG hf hh (hb k hk)
    · rw [show i+k*D = 0 by omega]
      intro z hz hn
      exact False.elim (hn (by simpa [Graded.W] using hz))
  · intro k hk
    have hd := hb k (by omega)
    have hd' := hb (k+1) (by omega)
    have ht : i+k*D+1 ≤ i+(k+1)*D := by rw [Nat.succ_mul]; omega
    obtain ⟨h₁,h₂,_⟩ := double_interval G hp hG hf hd hd' (Nat.le_succ _) ht
    exact Graded.detect_free_double hG hf hd (hs k hk 0 (by omega)) (h₂.trans h₁.symm)
  · intro k hk q hq
    exact Graded.active_of_singleton (i := i+k*D+1+q) hG (hs k hk (q+1) hq)

end Kourovka1489.Weights
