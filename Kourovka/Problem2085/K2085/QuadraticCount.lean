import K2085.Basic
import Mathlib.Data.List.Count
import Mathlib.Data.List.FinRange

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace K2085
open FreeGroup
variable {α : Type}

abbrev SurfaceBlock (α : Type) := α ⊕ (α × α)

/-- Each block is a square or a commutator with convention xyx⁻¹y⁻¹. -/
def blockWord : SurfaceBlock α → Word α
  | Sum.inl x => [(x,true),(x,true)]
  | Sum.inr (x,y) => [(x,true),(y,true),(x,false),(y,false)]

def blockNames : SurfaceBlock α → List α
  | Sum.inl x => [x]
  | Sum.inr (x,y) => [x,y]

/-- In some free basis this is a product of disjoint squares and commutators
using every generator exactly once in the list of block arguments. -/
def Surface (g : FreeGroup α) : Prop :=
  ∃ (e : FreeGroup α ≃* FreeGroup α) (bs : List (SurfaceBlock α)),
    e g = mk (bs.flatMap blockWord) ∧
    ∀ a, (bs.flatMap blockNames).countP (fun x => decide (x = a)) = 1

namespace Quadratic

def cnt (w : Word α) (a : α) := w.countP (fun x => decide (x.1 = a))

theorem occ_cnt (w : Word α) (a : α) : occ w a = cnt w a := by
  let P (i : Phase w) := (rhs w i).1 = a
  have h : {i : Phase w | P i}.toFinset = Finset.univ.filter P := by
    ext; simp
  have hc := (List.nodup_finRange w.length).card_eq_countP (P := P)
  rw [List.toFinset_finRange] at hc
  rw [occ,Set.ncard_eq_toFinset_card',h,hc]
  unfold cnt
  conv_rhs => arg 2; rw [← List.map_get_finRange w]
  rw [List.countP_map]
  rfl

@[simp] theorem cnt_nil (a : α) : cnt [] a = 0 := rfl

theorem cnt_cons (x : Letter α) (w : Word α) (a : α) :
    cnt (x :: w) a = cnt w a + if x.1 = a then 1 else 0 := by
  simp [cnt,List.countP_cons]

theorem cnt_one (x : Letter α) (a : α) :
    cnt [x] a = if x.1 = a then 1 else 0 := by simp [cnt_cons]

theorem cnt_self (x : Letter α) : cnt [x] x.1 = 1 := by simp [cnt_one]

theorem cnt_app (u v : Word α) (a : α) : cnt (u ++ v) a = cnt u a + cnt v a := by
  simp [cnt]

theorem cnt_bar (x : Letter α) (a : α) : cnt [bar x] a = cnt [x] a := by
  simp [bar,cnt_one]

theorem cnt_inv (u : Word α) (a : α) : cnt (invRev u) a = cnt u a := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [invRev_cons,cnt_app,ih,cnt_cons]
    change cnt u a + cnt [bar x] a = _
    rw [cnt_bar,cnt_one]

theorem cnt_blocks (bs : List (SurfaceBlock α)) (a : α) :
    cnt (bs.flatMap blockWord) a =
      2 * (bs.flatMap blockNames).countP (fun x => decide (x = a)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,cnt_app,ih,List.countP_append]
    rcases b with x | ⟨x,y⟩ <;>
      simp only [blockWord,blockNames,cnt_cons,cnt_nil,List.countP_cons,List.countP_nil,
        decide_eq_true_eq] <;> omega

theorem cnt_zero (w : Word α) (a : α) :
    cnt w a = 0 ↔ ∀ x ∈ w, x.1 ≠ a := by
  simp [cnt,List.countP_eq_zero]

theorem cnt_split (w : Word α) (a : α) (hn : cnt w a ≠ 0) :
    ∃ (u : Word α) (x : Letter α) (v : Word α), w = u ++ [x] ++ v ∧ x.1 = a := by
  rw [ne_eq,cnt_zero] at hn
  push Not at hn
  obtain ⟨x,hx,h⟩ := hn
  obtain ⟨u,v,he⟩ := List.mem_iff_append.mp hx
  exact ⟨u,x,v,by simpa using he,h⟩

theorem omitted (w : Word α) (a : α) (h : cnt w a = 0) :
    occ (mk w).toWord a = 0 := by
  rw [occ_cnt,toWord_mk,cnt_zero]
  exact fun x hx => (cnt_zero w a).mp h x (reduce.red.sublist.subset hx)

end Quadratic
end K2085
