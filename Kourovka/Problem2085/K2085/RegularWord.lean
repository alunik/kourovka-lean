import K2085.SeriesShift
import Mathlib.Data.List.Rotate
import Mathlib.Data.Bool.Basic
import Mathlib.Data.List.TakeDrop
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Torsion
import Mathlib.Tactic.Group

set_option autoImplicit false
noncomputable section
namespace K2085.Regular

open FreeGroup

variable {α : Type} {w : Word α}

private theorem red_eq_of_length {u v : Word α} (h : Red u v)
    (hl : u.length = v.length) : u = v := by
  cases h with
  | refl => rfl
  | tail h e =>
    have := Red.length_le h
    have := e.length
    omega

private theorem commute_red {u v : Word α} (hr : IsReduced (u ++ v))
    (hl : u.length = v.length) (hc : Commute (mk u) (mk v)) : u = v := by
  classical
  have e : mk (v ++ u) = mk (u ++ v) := hc.eq.symm
  have h : Red (v ++ u) (reduce (v ++ u)) := reduce.red
  rw [reduce.sound e, hr.reduce_eq] at h
  have he := red_eq_of_length h (by simp only [List.length_append, hl])
  exact (List.append_inj he.symm hl).1

private theorem bar_mem_last {v : Word α} {a : Letter α}
    (h : a ∈ (invRev v).head?) : bar a ∈ v.getLast? := by
  rw [invRev, ← List.map_reverse] at h
  rw [← List.head?_reverse]
  cases he : v.reverse with
  | nil => simp [he] at h
  | cons b t =>
    simp only [he, List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at h
    change bar b = a at h
    rw [← h, bar_bar]
    rfl

private theorem commute_same_length {u v : Word α} (hu : IsReduced u)
    (hv : IsCyclicallyReduced v) (hl : u.length = v.length)
    (hc : Commute (mk u) (mk v)) : u = v ∨ mk u = (mk v)⁻¹ := by
  classical
  by_cases hr : IsReduced (u ++ v)
  · exact Or.inl (commute_red hr hl hc)
  have hvi : IsReduced (invRev v) :=
    IsReduced.of_reduce_eq (by rw [reduce_invRev, hv.1.reduce_eq])
  have hr' : IsReduced (u ++ invRev v) := by
    apply List.isChain_append.mpr
    refine ⟨hu, hvi, ?_⟩
    intro a ha b hb hab
    by_contra hne
    apply hr
    apply List.isChain_append.mpr
    refine ⟨hu, hv.1, ?_⟩
    intro c hc d hd hcd
    have e : c = a := Option.some.inj (hc.symm.trans ha)
    subst c
    have e := hv.2 (bar b) (bar_mem_last hb) d hd (hab.symm.trans hcd)
    have hba : a.2 = (!b.2) := Bool.eq_not_iff.mpr hne
    exact hba.trans e
  right
  have hc' : Commute (mk u) (mk (invRev v)) := by rw [← inv_mk]; exact hc.inv_right
  rw [commute_red hr' (hl.trans invRev_length.symm) hc', inv_mk]

private theorem commute_root {a b : FreeGroup α} {k : ℕ} (hk : k ≠ 0)
    (h : Commute (a ^ k) b) : Commute a b := by
  have he : b * a * b⁻¹ = a := by
    apply pow_left_injective hk
    change (b * a * b⁻¹) ^ k = a ^ k
    rw [conj_pow, ← h.eq, mul_inv_cancel_right]
  exact (eq_mul_inv_iff_mul_eq.mp he.symm : a * b = b * a)

private theorem conj_ne_inverse (a b : FreeGroup α) (hb : b ≠ 1) :
    a * b * a⁻¹ ≠ b⁻¹ := by
  intro he
  have hc : Commute (a ^ 2) b := by
    change a ^ 2 * b = b * a ^ 2
    calc
      _ = a * (a * b * a⁻¹) * a := by rw [pow_two]; group
      _ = a * b⁻¹ * a := by rw [he]
      _ = (a * b * a⁻¹)⁻¹ * a ^ 2 := by group
      _ = _ := by rw [he, inv_inv]
  have h := commute_root (by decide : 2 ≠ (0 : ℕ)) hc
  rw [h.eq, mul_inv_cancel_right] at he
  exact hb (self_eq_inv.mp he)

private theorem cyclic_rotate (hw : IsCyclicallyReduced w) (n : ℕ) (hn : n ≤ w.length) :
    IsCyclicallyReduced (w.rotate n) := by
  have hr : IsReduced (w ++ (w ++ w)) := by
    simpa only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil] using (hw.flatten_replicate 3).1
  have h : IsReduced (w.rotate n ++ w.rotate n) := by
    apply hr.infix
    refine ⟨w.take n, w.drop n, ?_⟩
    rw [List.rotate_eq_drop_append_take hn]
    calc
      _ = (w.take n ++ w.drop n) ++
          ((w.take n ++ w.drop n) ++ (w.take n ++ w.drop n)) := by
        simp only [List.append_assoc]
      _ = _ := by rw [List.take_append_drop]
  have hh := List.isChain_append.mp h
  exact ⟨hh.1, hh.2.2⟩

private theorem rotate_ne (hroot : RootFree (FreeGroup.mk w)) {a b : ℕ}
    (hab : a < b) (hd : b - a < w.length) : w.rotate a ≠ w.rotate b := by
  intro h
  apply rootFree_shift hroot ⟨b - a, hd⟩ (by dsimp; omega)
  change w.drop (b-a) ++ w.take (b-a) = w
  rw [← List.rotate_eq_drop_append_take hd.le]
  apply List.rotate_injective a
  change (w.rotate (b-a)).rotate a = w.rotate a
  rw [List.rotate_rotate, Nat.sub_add_cancel hab.le, h]

/-- The index of the tail of the positively oriented edge used in phase i.
For a final negative letter this is the full word length. -/
def offset (w : Word α) (i : Phase w) : ℕ :=
  if (rhs w i).2 then i.val else i.val + 1

theorem offset_le (w : Word α) (i : Phase w) : offset w i ≤ w.length := by
  unfold offset
  split <;> omega

def tailPre (w : Word α) (i : Phase w) := FreeGroup.mk (w.take (offset w i))
def turnWord (w : Word α) (i : Phase w) := w.rotate (offset w i)

theorem turn_conj (w : Word α) (i : Phase w) :
    mk (turnWord w i) = (tailPre w i)⁻¹ * mk w * tailPre w i := by
  have e : mk w = tailPre w i * mk (w.drop (offset w i)) := by
    rw [tailPre, mul_mk, List.take_append_drop]
  rw [turnWord, List.rotate_eq_drop_append_take (offset_le w i), ← mul_mk]
  rw [e, inv_mul_cancel_left]
  rfl

private theorem turn_head (i : Phase w) (hi : (rhs w i).2 = true) :
    rhs w i ∈ (turnWord w i).head? := by
  rw [turnWord, List.rotate_eq_drop_append_take (offset_le w i), offset, ite_eq_left hi,
    List.drop_eq_getElem_cons i.isLt]
  rfl

private theorem turn_last (i : Phase w) (hi : (rhs w i).2 = false) :
    rhs w i ∈ (turnWord w i).getLast? := by
  rw [turnWord, List.rotate_eq_drop_append_take (offset_le w i), offset, hi, ite_eq_right (by decide),
    ← List.take_concat_get' _ _ i.isLt, ← List.append_assoc, List.getLast?_concat]
  rfl

private theorem turn_inj (hcy : IsCyclicallyReduced w) (hroot : RootFree (mk w))
    (i j : Phase w) (hgen : (rhs w i).1 = (rhs w j).1)
    (he : turnWord w i = turnWord w j) : i = j := by
  have hs : (rhs w i).2 = (rhs w j).2 := by
    have hc : IsCyclicallyReduced (turnWord w i) := cyclic_rotate hcy _ (offset_le w i)
    cases hi : (rhs w i).2 <;> cases hj : (rhs w j).2
    · rfl
    · have hh := turn_head j hj
      rw [← he] at hh
      have h := hc.2 _ (turn_last i hi) _ hh hgen
      exact hi.symm.trans (h.trans hj)
    · have hh := turn_last j hj
      rw [← he] at hh
      have h := hc.2 _ hh _ (turn_head i hi) hgen.symm
      exact hi.symm.trans (h.symm.trans hj)
    · rfl
  unfold turnWord offset at he
  rw [hs] at he
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · split at he <;> exact (rotate_ne hroot (by omega) (by omega) he).elim
  · exact hij
  · split at he <;> exact (rotate_ne hroot (by omega) (by omega) he.symm).elim

/-- Distinct occurrences of one generator, referred to its positive tail, induce
noncommuting cyclically reduced conjugates, even after taking positive powers. -/
theorem turn_separate (hcy : IsCyclicallyReduced w) (hroot : RootFree (mk w))
    (i j : Phase w) (hgen : (rhs w i).1 = (rhs w j).1) (hne : i ≠ j)
    (k : ℕ) : ¬ Commute (mk (turnWord w i) ^ (k + 1)) (mk (turnWord w j)) := by
  classical
  intro h
  have hi : IsCyclicallyReduced (turnWord w i) := cyclic_rotate hcy _ (offset_le w i)
  have hj : IsCyclicallyReduced (turnWord w j) := cyclic_rotate hcy _ (offset_le w j)
  have hl : (turnWord w i).length = (turnWord w j).length := by simp [turnWord]
  have hc := commute_root (Nat.succ_ne_zero k) h
  rcases commute_same_length hi.1 hj hl hc with he | he
  · exact hne (turn_inj hcy hroot i j hgen he)
  · have hj' : mk (turnWord w j) ≠ 1 := by
      intro h1
      have heq := congrArg FreeGroup.toWord h1
      rw [FreeGroup.toWord_mk, hj.1.reduce_eq, FreeGroup.toWord_one] at heq
      have hx := congrArg List.length heq
      rw [turnWord, List.length_rotate, List.length_nil] at hx
      have := i.isLt
      omega
    apply conj_ne_inverse ((tailPre w i)⁻¹ * tailPre w j) (mk (turnWord w j)) hj'
    rw [← he, turn_conj, turn_conj]
    group

end K2085.Regular
