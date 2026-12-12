import Caprace.Chains
import Caprace.Active

/-! A pathwise upper bound, in a common finite index set independent of the forest. -/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace Caprace.ExcTree
open Cost Stopping

variable {n R k : ℕ} {C : ℝ}

def candidates (n R : ℕ) := (pool R).filter fun b => Retained (n+1) b ∧ IsSeed b

theorem bases_sub (D : Forest n R) (w : ExcTree → ℝ) :
    bases (active D) w ⊆ candidates n R := by
  intro b hb
  obtain ⟨hc,hs⟩ := mem_filter.mp hb
  obtain ⟨hp,hr,_⟩ := mem_filter.mp (mem_filter.mp hc).1
  exact mem_filter.mpr ⟨hp,hr,hs⟩

theorem height_le_radius {t : ExcTree} (ht : t ∈ pool R) : t.height ≤ R := by
  have ha := (mem_pool_iff.mp ht).2
  rw [length_word,aCount] at ha
  have := height_le_nodes t
  omega

def passes (Gd : Finset (Forest n R)) (b : ExcTree) (D : Forest n R)
    (x : Fin k → Choice R) : Prop :=
  D ∈ Gd ∧ b.height+k ≤ R ∧ (∀ i, Low (b.height+i.val) (x i).val) ∧
    D.data.Success (build b x)

def payout (Gd : Finset (Forest n R)) (C : ℝ) (b : ExcTree) (D : Forest n R)
    (x : Fin k → Choice R) : ℝ :=
  if b ∈ bases (active D) (wt C (n+1)) ∧ passes Gd b D x then atWt C (n+1) b k else 0

def costSum (Gd : Finset (Forest n R)) (C : ℝ) (D : Forest n R) (b : ExcTree)
    (x : Fin k → Choice R) : ℝ :=
  factors (active D) (wt C (n+1)) b.height x * payout Gd C b D x

theorem payout_nonneg (Gd : Finset (Forest n R)) (C : ℝ) (b : ExcTree) (D : Forest n R)
    (x : Fin k → Choice R) : 0 ≤ payout Gd C b D x := by
  unfold payout
  split
  · exact (weightAt_pos _ _ _ _ _ _).le
  · exact le_rfl

theorem costSum_nonneg (Gd : Finset (Forest n R)) (C : ℝ) (D : Forest n R) (b : ExcTree)
    (x : Fin k → Choice R) : 0 ≤ costSum Gd C D b x :=
  mul_nonneg (prod_nonneg fun _ _ => localWt_nonneg _ (wt_nonneg _ _) _ _)
    (payout_nonneg _ _ _ _ _)

theorem tree_term {Gd : Finset (Forest n R)} {D : Forest n R} (hg : D ∈ Gd) (t : ExcTree)
    (ht : t ∈ counted (active D) height (wt C (n+1)) ε) :
    wt C (n+1) t ≤ ∑ b ∈ candidates n R, ∑ k ∈ range (R+1),
      ∑ x : Fin k → Choice R, if build b x = t then costSum Gd C D b x else 0 := by
  obtain ⟨b,hb,k,x,hx,hj,hlo,hw⟩ := obtain_base (active_admitted D) ht
  obtain ⟨hp,_,hs⟩ := mem_filter.mp (mem_filter.mp ht).1
  have hj' := height_le_radius hp
  have hn (u : ExcTree) {l : ℕ} (y : Fin l → Choice R) :
      0 ≤ if build u y = t then costSum Gd C D u y else 0 :=
    ite_nonneg (costSum_nonneg _ _ _ _ _) le_rfl
  refine le_trans ?_ (single_le_sum (fun u _ => sum_nonneg fun _ _ =>
    sum_nonneg fun y _ => hn u y) (bases_sub D _ hb))
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun y _ => hn b y)
    (mem_range.mpr (show k < R+1 by omega)))
  refine le_trans ?_ (single_le_sum (fun y _ => hn b y) (mem_univ x))
  have ha : passes Gd b D x := ⟨hg, by omega, hlo, hx ▸ hs⟩
  rw [ite_eq_left hx.symm, costSum, payout, ite_eq_left ⟨hb,ha⟩, mul_comm]
  exact (hw 0).le

theorem tree_sum {Gd : Finset (Forest n R)} {D : Forest n R} (hg : D ∈ Gd) (C : ℝ) :
    ∑ t ∈ counted (active D) height (wt C (n+1)) ε, wt C (n+1) t ≤
      ∑ b ∈ candidates n R, ∑ k ∈ range (R+1),
        ∑ x : Fin k → Choice R, costSum Gd C D b x := by
  refine le_trans (sum_le_sum (tree_term hg)) ?_
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [sum_ite_eq]
  split
  · exact le_rfl
  · exact costSum_nonneg _ _ _ _ _

end Caprace.ExcTree
