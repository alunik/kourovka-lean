import Caprace.Counting
import Caprace.Decorations
import Caprace.TreeWeight

/-! Predictable choices of side lists and their uniformly bounded total mass. -/
set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace Caprace.Cost

def A : ℝ := Real.log 16
def rate : ℝ := 1 / 2^20

theorem A_pos : 0 < A := Real.log_pos (by norm_num)
theorem rate_pos : 0 < rate := by norm_num [rate]
theorem expA : Real.exp A = 16 := Real.exp_log (by norm_num)
theorem exp4 : Real.exp (4*A) = G := by
  rw [show (4:ℝ) = ↑(4:ℕ) by norm_num, Real.exp_nat_mul, expA]

end Caprace.Cost
namespace Caprace.ExcTree
open Cost Stopping ListMass

def wt (C : ℝ) (d : ℕ) := weight A C d rate
def atWt (C : ℝ) (d : ℕ) := weightAt A C d rate

variable {C : ℝ} {d R : ℕ}
theorem wt_nonneg (C : ℝ) (d : ℕ) (t : ExcTree) : 0 ≤ wt C d t := weight_nonneg _ _ _ _ _
theorem wt_bstep (C : ℝ) (d : ℕ) (b : Bool) : wt C d (bstep b) = 1/16 := by
  rw [wt, weight_bstep, Real.exp_neg, expA, one_div]

theorem wt_seed {ts : List ExcTree} (hC : 0 ≤ C) (s : Bool) (hs : ¬ UniqueLeader ts) :
    wt C d (node s ts) = G * mass (wt C d) ts := by
  rw [wt, weight_seed hC hs, exp4]
  rfl

def choices (R : ℕ) : Finset Decor := univ ×ˢ (forests R ×ˢ forests R)
abbrev Choice (R : ℕ) := ↥(choices R)

instance (R : ℕ) : Nonempty (Choice R) :=
  ⟨⟨(false,[],[]),mem_product.mpr ⟨mem_univ _,mem_product.mpr
    ⟨mem_forests (by simp),mem_forests (by simp)⟩⟩⟩⟩

def available (X : Finset ExcTree) (k : ℕ) (l : List ExcTree) : Prop :=
  maxHeight l < k ∧ ∀ t ∈ l, realNode t → t ∈ X

def allowed (X : Finset ExcTree) (w : ExcTree → ℝ) (k : ℕ) (p : Decor) : Prop :=
  levelSum X height w (k+1) ≤ ε ∧ available X k p.2.1 ∧ available X k p.2.2

def localCost (w : ExcTree → ℝ) (p : Decor) : ℝ :=
  G * mass w p.2.1 * mass w p.2.2

def localWt (X : Finset ExcTree) (w : ExcTree → ℝ) (k : ℕ) (p : Decor) : ℝ :=
  if allowed X w k p then localCost w p else 0

theorem localWt_nonneg (X : Finset ExcTree) {w : ExcTree → ℝ} (hw : ∀ t, 0 ≤ w t)
    (k : ℕ) (p : Decor) : 0 ≤ localWt X w k p := by
  unfold localWt
  split
  · exact mul_nonneg (mul_nonneg G_pos.le (nonneg hw _)) (nonneg hw _)
  · exact le_rfl

theorem action_bound {X : Finset ExcTree} (h : Admitted d R X) (C : ℝ) (k : ℕ) :
    ∑ p : Choice R, localWt X (wt C d) k p ≤ M := by
  let w := wt C d
  rw [show (∑ p : Choice R, localWt X w k p) = ∑ p ∈ choices R, localWt X w k p
    from Finset.sum_attach (choices R) (localWt X w k)]
  by_cases hk : levelSum X height w (k+1) ≤ ε
  · let Y := eligible X height w ε
    let L := (forests R).filter (available X k)
    have hy : ∀ t ∈ Y, t.height ≠ 0 := fun _ ht => ht_pos h (mem_filter.mp ht).1
    have hL : ∀ l ∈ L, ∀ t ∈ l, t ∈ letters Y := by
      intro l hl t ht
      have ha : available X k l := (mem_filter.mp hl).2
      cases t with
      | bstep b => cases b <;> simp [letters]
      | node s xs =>
        apply mem_insert_of_mem
        apply mem_insert_of_mem
        apply mem_filter.mpr
        have ht' := (height_le_maxHeight ht).trans ha.1.le
        exact ⟨ha.2 _ ht (by simp [realNode]),
          (level_mono X height (wt_nonneg C d) (Nat.succ_le_succ ht')).trans hk⟩
    have hm := side_lists_bound hy (eligible_mass X height (wt_nonneg C d) ε_pos.le)
      (wt_nonneg C d) (wt_bstep C d) L hL
    have hset : (choices R).filter (allowed X w k) = univ ×ˢ (L ×ˢ L) := by
      ext p
      simp only [choices, L, mem_product, mem_filter, allowed, hk, true_and, mem_univ]
      tauto
    change ∑ p ∈ choices R, (if allowed X w k p then localCost w p else 0) ≤ M
    rw [← sum_filter, hset, sum_product]
    simp only [sum_product, localCost, ← mul_sum, ← sum_mul, sum_const, card_univ,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
    have hn : 0 ≤ ∑ l ∈ L, mass w l := sum_nonneg fun _ _ => nonneg (wt_nonneg _ _) _
    have hp := mul_le_mul hm hm hn (by norm_num)
    unfold M G
    change (∑ l ∈ L, mass w l) ≤ 2 at hm
    nlinarith
  · change ∑ p ∈ choices R, localWt X w k p ≤ M
    simpa only [localWt, allowed, hk, false_and, ite_false, sum_const_zero] using M_pos.le

end Caprace.ExcTree
