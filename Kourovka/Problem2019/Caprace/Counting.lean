import Caprace.TreeSeeds
import Caprace.SeedMass

/-! Every counted seed is either a horizontal leaf with a long interior
or has at least two children which were eligible before stopping. -/
set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace Caprace.ExcTree
open Cost Stopping ListMass

variable {w : ExcTree → ℝ} {X : Finset ExcTree} {d R : ℕ}

def IsSeed : ExcTree → Prop
  | .bstep _ => False
  | .node _ xs => ¬ UniqueLeader xs

def Admitted (d R : ℕ) (X : Finset ExcTree) : Prop :=
  ∀ t ∈ X, t ∈ pool R ∧ Retained d t ∧
    ∀ s xs, t = node s xs → ∀ u ∈ xs, realNode u → u ∈ X

theorem seed_options {xs : List ExcTree} (hd : 64 ≤ d) (ht : ¬ UniqueLeader xs)
    (hl : maxHeight xs = 0 → d ≤ bSteps xs) :
    64 ≤ xs.length ∨ 2 ≤ tally realNode xs := by
  by_cases hm : maxHeight xs = 0
  · left
    have he : bSteps xs = xs.length := by
      clear ht hl
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        cases x with
        | bstep b => simp [ih (by simpa using hm), Nat.add_comm]
        | node => simp at hm
    exact le_trans hd ((hl hm).trans_eq he)
  · right
    obtain ⟨l,t,m,u,r,rfl,ht',hu⟩ := two_nodes_of_tie ht (Nat.pos_of_ne_zero hm)
    simp only [tally_append, tally]
    rw [ite_eq_left (show realNode t from ht'), ite_eq_left (show realNode u from hu)]
    omega

def bases (X : Finset ExcTree) (w : ExcTree → ℝ) :=
  (counted X height w ε).filter IsSeed

theorem ht_pos (h : Admitted d R X) {t : ExcTree} (ht : t ∈ X) : t.height ≠ 0 := by
  obtain ⟨s, xs, rfl⟩ := (mem_pool_iff.mp (h t ht).1).1
  simp

theorem side_known (h : Admitted d R X) (h0 : ∀ t, 0 ≤ w t)
    {s : Bool} {ts : List ExcTree} (hc : node s ts ∈ counted X height w ε)
    {t : ExcTree} (ht : t ∈ ts) : t ∈ letters (eligible X height w ε) := by
  cases t with
  | bstep r => cases r <;> simp [letters]
  | node u rs =>
    have hx := (h _ (mem_filter.mp hc).1).2.2 s ts rfl _ ht (by simp [realNode])
    exact mem_insert_of_mem (mem_insert_of_mem (eligible_of_shorter h0 hc hx
      (Nat.lt_succ_of_le (height_le_maxHeight ht))))

def intList : ExcTree → List ExcTree
  | bstep _ => []
  | node _ xs => xs

theorem seed_mass (hd : 64 ≤ d) (h : Admitted d R X)
    (h0 : ∀ t, 0 ≤ w t) (hb : ∀ r, w (bstep r) = 1/16)
    (hs : ∀ s l, ¬UniqueLeader l → w (node s l) = G * mass w l) :
    ∑ t ∈ bases X w, w t ≤ ε/8 := by
  let Y := eligible X height w ε
  let L := (bases X w).image intList
  have hL : ∀ ts ∈ L, ∀ t ∈ ts, t ∈ letters Y := by
    intro ts hts t ht
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hts
    cases u with
    | bstep => simp [intList] at ht
    | node s us => exact side_known h h0 (mem_filter.mp hu).1 ht
  have ho : ∀ ts ∈ L, 64 ≤ ts.length ∨ 2 ≤ tally realNode ts := by
    intro ts hts
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hts
    obtain ⟨hc, hk⟩ := mem_filter.mp hu
    cases u with
    | bstep => exact False.elim hk
    | node s us =>
      exact seed_options hd hk ((h _ (mem_filter.mp hc).1).2.1).1
  have hy : ∀ t ∈ Y, t.height ≠ 0 := fun _ ht => ht_pos h (mem_filter.mp ht).1
  have hm := seeds_bound hy (eligible_mass X height h0 ε_pos.le) h0 hb L hL ho
  let f : Bool × List ExcTree → ExcTree := fun p => node p.1 p.2
  let g : ExcTree → ℝ := fun t => G * mass w t.intList
  have hg (t) : 0 ≤ g t := mul_nonneg G_pos.le (nonneg h0 _)
  have hs' : bases X w ⊆ (univ ×ˢ L).image f := by
    intro t ht
    cases t with
    | bstep => exact False.elim (mem_filter.mp ht).2
    | node s l =>
      exact mem_image.mpr ⟨(s,l), mem_product.mpr
        ⟨mem_univ _, mem_image.mpr ⟨node s l, ht, rfl⟩⟩, rfl⟩
  calc
    _ = ∑ t ∈ bases X w, g t := by
      apply sum_congr rfl
      intro t ht
      cases t with
      | bstep => exact False.elim (mem_filter.mp ht).2
      | node s l => exact hs s l (mem_filter.mp ht).2
    _ ≤ ∑ t ∈ (univ ×ˢ L).image f, g t :=
      sum_le_sum_of_subset_of_nonneg hs' (fun _ _ _ => hg _)
    _ ≤ ∑ p ∈ univ ×ˢ L, g (f p) := sum_image_le_of_nonneg (fun _ _ => hg _)
    _ = 2 * G * ∑ l ∈ L, mass w l := by
      rw [sum_product]
      simp only [g, f, intList, ← mul_sum, sum_const, card_univ, Fintype.card_bool,
        nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]
      ring
    _ ≤ _ := hm

end Caprace.ExcTree
