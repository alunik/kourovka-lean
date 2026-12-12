import Caprace.Splice
import Caprace.MassSum
import Caprace.Rates

/-! Removing the fixed transition signs and the conditioning, then summing the
side weights. All estimates are joint estimates with the regular event. -/
set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace Caprace.ExcTree
open Cost Stopping

variable {n R k : ℕ} {C : ℝ} {Gd : Finset (Forest n R)}

abbrev Policy (n R k : ℕ) := Fin k → Forest n R → Choice R

def follow (b : ExcTree) (π : Policy n R k) (D : Forest n R) (i : Fin k) : Choice R :=
  π i (D.history (b.height+i.val))

def fixedPass (Gd : Finset (Forest n R)) (b : ExcTree) (π : Policy n R k)
    (s : Fin k → Bool) (D : Forest n R) : Prop :=
  passes Gd b D (follow b π D) ∧ ∀ i, (follow b π D i).val.1 = s i

def SpineBound (Gd : Finset (Forest n R)) : Prop :=
  ∀ b ∈ candidates n R, ∀ k : ℕ, b.height+k ≤ R →
    ∀ (π : Policy n R k) (s : Fin k → Bool) (D : Forest n R), D.data.Success b →
    uProb (fun W => fixedPass Gd b π s (D.splice b.height W)) ≤
      Rates.pref (n+1) (b.bCount+k) * Rates.σ (n+1)^k

def Absorbs (C : ℝ) (d : ℕ) : Prop :=
  ∀ B k : ℕ, 0 < B → (2 : ℝ)^k * (Rates.pref d (B+k) * Rates.σ d^k) ≤
      Real.exp (seedCap C d B) * rate^k

theorem bCount_pos {b : ExcTree} (hb : b ∈ candidates n R) : 0 < b.bCount := by
  obtain ⟨hp,hr,_⟩ := mem_filter.mp hb
  obtain ⟨s,ts,rfl⟩ := (mem_pool_iff.mp hp).1
  exact lt_of_lt_of_le (by simp) (retained_height_le_bCount (Nat.succ_pos n) hr)

theorem sign_bound (h : SpineBound Gd) (hc : Absorbs C (n+1))
    {b : ExcTree} (hb : b ∈ candidates n R) (π : Policy n R k) (D : Forest n R)
    (hs : D.data.Success b) :
    uProb (fun W => passes Gd b (D.splice b.height W)
      (follow b π (D.splice b.height W))) ≤
      min 1 (Real.exp (seedCap C (n+1) b.bCount) * rate^k) := by
  refine le_min (uProb_le_one _) ?_
  by_cases hk : b.height+k ≤ R
  · let P := fun (s : Fin k → Bool) (W : Forest n R) =>
      fixedPass Gd b π s (D.splice b.height W)
    refine le_trans ?_ ((uProb_biUnion_le univ P).trans ?_)
    · apply uProb_mono
      intro W hw
      exact ⟨fun i => (follow b π (D.splice b.height W) i).val.1,mem_univ _,hw,fun _ => rfl⟩
    refine (sum_le_sum (fun s _ => h b hb k hk π s D hs)).trans ?_
    simpa only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using
        hc b.bCount k (bCount_pos hb)
  · have hz : ∀ W, ¬ passes Gd b (D.splice b.height W)
        (follow b π (D.splice b.height W)) := fun _ t => hk t.2.1
    simpa [hz,uProb] using mul_nonneg (Real.exp_pos (seedCap C (n+1) b.bCount)).le
      (pow_nonneg rate_pos.le k)

def initial (C : ℝ) (b : ExcTree) (D : Forest n R) : ℝ :=
  if b ∈ bases (active D) (wt C (n+1)) then wt C (n+1) b else 0

theorem initial_nonneg (C : ℝ) (b : ExcTree) (D : Forest n R) : 0 ≤ initial C b D := by
  unfold initial
  split
  · exact wt_nonneg _ _ _
  · exact le_rfl

theorem payout_bound (h : SpineBound Gd) (hc : Absorbs C (n+1)) (hC : 0 ≤ C)
    {b : ExcTree} (hb : b ∈ candidates n R) (π : Policy n R k) :
    ∑ D, payout Gd C b D (follow b π D) ≤
      (∑ D : Forest n R, initial C b D) * rate^k := by
  let E := fun D : Forest n R => b ∈ bases (active D) (wt C (n+1))
  let P := fun D => passes Gd b D (follow b π D)
  let q := min 1 (Real.exp (seedCap C (n+1) b.bCount) * rate^k)
  have ha : atWt C (n+1) b k * q = wt C (n+1) b * rate^k := by
    obtain ⟨hp,_,hseed⟩ := mem_filter.mp hb
    obtain ⟨s,ts,rfl⟩ := (mem_pool_iff.mp hp).1
    exact weightAt_seed_absorb hC rate_pos hseed k
  have hq : uProb (fun D => E D ∧ P D) ≤ uProb E * q := by
    refine Forest.splice_bound E P b.height q (fun _ _ he => bases_of_history he _) ?_
    intro D hd
    exact sign_bound h hc hb π D (mem_filter.mp (mem_filter.mp (mem_filter.mp hd).1).1).2.2
  have ht : 0 ≤ atWt C (n+1) b k := (weightAt_pos _ _ _ _ _ _).le
  unfold uProb at hq
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)] at hq
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hq ht).trans ?_)
  · rw [sum_mul]
    apply sum_le_sum
    intro D _
    by_cases hh : E D ∧ P D
    · simp only [E,P] at hh
      simp only [payout,E,P,ite_eq_left hh,one_mul,le_refl]
    · simp only [E,P] at hh
      simp only [payout,E,P,ite_eq_right hh,zero_mul,le_refl]
  · rw [mul_assoc, mul_comm q, ha, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg rate_pos.le _)
    rw [sum_mul]
    apply sum_le_sum
    intro D _
    by_cases hh : E D
    · simp only [E] at hh
      simp only [initial,E,ite_eq_left hh,one_mul,le_refl]
    · simp only [E] at hh
      simp only [initial,E,ite_eq_right hh,zero_mul,le_refl]

end Caprace.ExcTree
