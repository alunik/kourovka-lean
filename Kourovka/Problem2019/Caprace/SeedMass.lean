import Caprace.Stopping
import Mathlib.Tactic.NormNum

/-! Bounding the total seed mass at a finite word cutoff by inflating
the weights on letters or nontrivial children. -/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace Caprace
namespace Cost
abbrev ε : ℝ := 1 / 2^32
abbrev M : ℝ := 2^19
abbrev G : ℝ := 16^4
theorem ε_pos : 0 < ε := by norm_num [ε]
theorem ε_lt : ε < 1 := by norm_num [ε]
theorem M_pos : 0 < M := by norm_num [M]
theorem G_pos : 0 < G := by norm_num [G]
end Cost

namespace ExcTree
open Cost Stopping ListMass

def letters (Y : Finset ExcTree) := insert (bstep true) (insert (bstep false) Y)

theorem letters_sum {Y : Finset ExcTree} {w : ExcTree → ℝ} (hy : ∀ t ∈ Y, t.height ≠ 0)
    : ∑ t ∈ letters Y, w t = w (bstep true) + (w (bstep false) + ∑ t ∈ Y, w t) := by
  have h (b : Bool) : bstep b ∉ Y := fun hb => hy _ hb rfl
  simp [letters, sum_insert, h]

def realNode (t : ExcTree) : Prop := t.height ≠ 0

theorem tilt_all_bound {Y : Finset ExcTree} {w : ExcTree → ℝ}
    (hy : ∀ t ∈ Y, t.height ≠ 0) (hY : ∑ t ∈ Y, w t ≤ ε)
    (hb : ∀ r, w (bstep r) = 1/16) :
    ∑ t ∈ letters Y, tilt (fun _ => True) w (1/2) t ≤ 1/2 := by
  rw [letters_sum hy]
  simp only [tilt, ite_true, hb, ← sum_div]
  unfold ε at hY
  linarith

theorem tilt_node_bound {Y : Finset ExcTree} {w : ExcTree → ℝ}
    (hy : ∀ t ∈ Y, t.height ≠ 0) (hY : ∑ t ∈ Y, w t ≤ ε)
    (hb : ∀ r, w (bstep r) = 1/16) :
    ∑ t ∈ letters Y, tilt realNode w (4*ε) t ≤ 1/2 := by
  have h : ∑ t ∈ Y, tilt realNode w (4*ε) t = (∑ t ∈ Y, w t) / (4*ε) := by
    rw [sum_div]
    apply sum_congr rfl
    intro t ht
    exact ite_eq_left (hy t ht)
  rw [letters_sum hy, h]
  simp only [tilt, realNode, height_bstep, ne_eq, not_true_eq_false, ite_false, hb]
  have h' : (∑ t ∈ Y, w t) / (4*ε) ≤ 1/4 := by
    rw [div_le_iff₀ (by have := ε_pos; positivity)]
    rw [show (1:ℝ) / 4 * (4 * ε) = ε by ring]
    exact hY
  linarith only [h']

theorem tally_all (l : List ExcTree) : tally (fun _ => True) l = l.length := by
  induction l <;> simp [tally, *, Nat.add_comm]

theorem tally_append {α : Type*} (p : α → Prop) (l r : List α) :
    tally p (l ++ r) = tally p l + tally p r := by
  induction l <;> simp [tally, *, Nat.add_assoc]

/-- The weaker coefficient here leaves room for all orientations of the
horizontal letters without imposing their reduced-word test. -/
theorem seeds_bound {Y : Finset ExcTree} {w : ExcTree → ℝ}
    (hy : ∀ t ∈ Y, t.height ≠ 0) (hY : ∑ t ∈ Y, w t ≤ ε)
    (hw : ∀ t, 0 ≤ w t) (hb : ∀ r, w (bstep r) = 1/16)
    (L : Finset (List ExcTree)) (hL : ∀ ts ∈ L, ∀ t ∈ ts, t ∈ letters Y)
    (hs : ∀ ts ∈ L, 64 ≤ ts.length ∨ 2 ≤ tally realNode ts) :
    2 * G * (∑ ts ∈ L, mass w ts) ≤ ε / 8 := by
  let p := fun l : List ExcTree => 64 ≤ l.length
  have ha : ∑ ts ∈ L.filter p, mass w ts ≤ (1/2 : ℝ)^64 * 2 := by
    refine marked_bound hw (by norm_num) (by norm_num) (tilt_all_bound hy hY hb) _
      (fun ts ht => hL ts (mem_filter.mp ht).1) ?_
    intro ts ht
    rw [tally_all]
    exact (mem_filter.mp ht).2
  have hc : ∑ ts ∈ L.filter (fun t => ¬p t), mass w ts ≤ (4*ε)^2 * 2 := by
    refine marked_bound hw (by norm_num [ε]) (by norm_num [ε]) (tilt_node_bound hy hY hb) _
      (fun ts ht => hL ts (mem_filter.mp ht).1) ?_
    intro ts ht
    exact (hs ts (mem_filter.mp ht).1).resolve_left (mem_filter.mp ht).2
  rw [← sum_filter_add_sum_filter_not L p (mass w)]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add ha hc) (by norm_num [G])) ?_
  norm_num [G, ε]

theorem side_lists_bound {Y : Finset ExcTree} {w : ExcTree → ℝ}
    (hy : ∀ t ∈ Y, t.height ≠ 0) (hY : ∑ t ∈ Y, w t ≤ ε)
    (hw : ∀ t, 0 ≤ w t) (hb : ∀ r, w (bstep r) = 1/16)
    (L : Finset (List ExcTree)) (hL : ∀ ts ∈ L, ∀ t ∈ ts, t ∈ letters Y) :
    ∑ ts ∈ L, mass w ts ≤ 2 := by
  refine lists_bound hw ?_ L hL
  rw [letters_sum hy, hb, hb]
  unfold ε at hY
  linarith

end ExcTree
end Caprace
