import Caprace.Policy
import Caprace.Sampler
set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace Caprace.ExcTree
open Cost Stopping

variable {n R k : ℕ} {C : ℝ} {Gd : Finset (Forest n R)}
theorem policy_bound (h : SpineBound Gd) (hc : Absorbs C (n+1)) (hC : 0 ≤ C)
    {b : ExcTree} (hb : b ∈ candidates n R) (k : ℕ) :
    ∑ D, ∑ x : Fin k → Choice R, costSum Gd C D b x ≤
      (∑ D : Forest n R, initial C b D) * (M*rate)^k := by
  have h₀ := Sampling.weighted_le
    (fun (D : Forest n R) (i : Fin k) => D.history (b.height+i.val))
    (fun i D (p : Choice R) => localWt (active D) (wt C (n+1)) (b.height+i.val) p.val)
    (fun D (x : Fin k → Choice R) => payout Gd C b D x) M
    ((∑ D : Forest n R, initial C b D) * rate^k) M_pos
    (fun _ _ _ => localWt_nonneg _ (wt_nonneg _ _) _ _)
    (fun _ _ => payout_nonneg _ _ _ _ _) (fun _ D => action_bound (active_admitted D) C _)
    (fun π => payout_bound h hc hC hb π)
  simp only [localWt_history,Fintype.card_fin] at h₀
  rw [mul_pow, mul_left_comm (∑ D : Forest n R, initial C b D)]
  exact h₀

end Caprace.ExcTree
