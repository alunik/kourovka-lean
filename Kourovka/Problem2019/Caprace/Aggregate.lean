import Caprace.PolicySum

/-! Summation over all radii-truncated trees and extraction of a successful data set. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace Caprace.ExcTree
open Cost Stopping

variable {n R : ℕ} {C : ℝ} {Gd : Finset (Forest n R)}

theorem chain_geom (N : ℕ) : ∑ k ∈ range N, (M*rate)^k ≤ 2 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ', pow_zero]
    simp only [pow_succ (M*rate), ← sum_mul]
    rw [show M*rate = 1/2 by norm_num [M,rate]] at ih ⊢
    linarith

theorem initial_bound (hd : 64 ≤ n+1) (hC : 0 ≤ C) (D : Forest n R) :
    ∑ b ∈ candidates n R, initial C b D ≤ ε / 8 := by
  unfold initial
  rw [← sum_filter, show (candidates n R).filter
      (fun b => b ∈ bases (active D) (wt C (n+1))) = bases (active D) (wt C (n+1)) by
    ext b
    exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨bases_sub D _ h,h⟩⟩]
  exact seed_mass hd (active_admitted D) (wt_nonneg _ _) (wt_bstep _ _)
    (fun s _ => wt_seed hC s)

theorem per_base (h : SpineBound Gd) (hc : Absorbs C (n+1)) (hC : 0 ≤ C)
    {b : ExcTree} (hb : b ∈ candidates n R) :
    ∑ D ∈ Gd, ∑ k ∈ range (R+1), ∑ x : Fin k → Choice R, costSum Gd C D b x ≤
      ∑ D : Forest n R, initial C b D * 2 := by
  rw [sum_comm, ← sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (chain_geom (R+1))
    (sum_nonneg fun D _ => initial_nonneg C b D))
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ Gd)
    (fun _ _ _ => sum_nonneg (fun _ _ => costSum_nonneg _ _ _ _ _))) (policy_bound h hc hC hb k)

private theorem strict_fourth (x y : ℝ) (h : 0 < x * y) : x * (y/8 * 2) < x * y / 2 := by
  linarith

theorem sum_bound (h : SpineBound Gd) (hc : Absorbs C (n+1)) (hC : 0 ≤ C)
    (hd : 64 ≤ n+1) :
    ∑ D ∈ Gd, ∑ t ∈ counted (active D) height (wt C (n+1)) ε, wt C (n+1) t <
      (Fintype.card (Forest n R) : ℝ) * ε / 2 := by
  refine lt_of_le_of_lt (sum_le_sum fun _ hD => tree_sum hD C) ?_
  rw [sum_comm]
  refine lt_of_le_of_lt (sum_le_sum fun _ hb => per_base h hc hC hb) ?_
  rw [sum_comm]
  have h₂ (D : Forest n R) :
      ∑ b ∈ candidates n R, initial C b D * 2 ≤ ε/8 * 2 := by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (initial_bound hd hC D) (by norm_num)
  refine lt_of_le_of_lt (sum_le_sum fun D _ => h₂ D) ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  have hh : 0 < (Fintype.card (Forest n R) : ℝ) * ε := mul_pos (by positivity) ε_pos
  exact strict_fourth _ _ hh

theorem successful (h : SpineBound Gd) (hc : Absorbs C (n+1)) (hC : 0 ≤ C)
    (hd : 64 ≤ n+1) (hg : (Fintype.card (Forest n R) : ℝ) / 2 ≤ Gd.card)
    (hl : ∀ t, Retained (n+1) t → t.bCount ≤ t.aCount → 1 ≤ wt C (n+1) t) :
    ∃ D : Schreier.Data n, D.biasUpTo R := by
  obtain ⟨D,_,hm⟩ := pick_environment active height (wt_nonneg C (n+1)) ε_pos Gd hg
    (sum_bound h hc hC hd)
  exact ⟨D.data, (noBad_of_mass D hl hm).biasUpTo⟩

end Caprace.ExcTree
