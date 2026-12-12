import Caprace.Probe

/-! Entry to the first marked letter only uses the exposed history.
The lower-height prefix can therefore be removed before applying the estimate. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Caprace.Probe
open Schreier

variable {n R k H : ℕ} {D E : Forest n R} {σ : ℕ → Bool}

theorem choose_mark {s : Bool} {w : List (Signed (Letter n s))}
    (hu : ∀ a ∈ w, a.1.height ≤ H) (he : ∃ a ∈ w, a.1.height = H) :
    ∃ l z u, w = l ++ z :: u ∧ (∀ a ∈ l, a.1.height < H) ∧ z.1.height = H := by
  induction w with
  | nil => simp at he
  | cons a w ih =>
    by_cases h : a.1.height = H
    · exact ⟨[],a,w,rfl,by simp,h⟩
    obtain ⟨l,z,u,hw,hl,hz⟩ := ih (fun _ ha => hu _ (List.mem_cons_of_mem _ ha)) (by
      obtain ⟨b,hb,he⟩ := he
      exact ⟨b,(List.mem_cons.mp hb).resolve_left (by rintro rfl; contradiction),he⟩)
    refine ⟨a::l,z,u,by rw [hw]; rfl,?_,hz⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact lt_of_le_of_ne (hu _ (List.mem_cons_self)) h
    · exact hl b hb

theorem action_past (σ : ℕ → Bool) (k : ℕ) {j : ℕ} (he : D.history j = E.history j)
    (y : Letter n (σ 0)) (hy : y.height+k ≤ j) : action σ D k y = action σ E k y := by
  ext x i
  rw [action_digit,action_digit]
  have h : ∀ a : Letter n (σ i.val), a.height < j →
      value D (σ (i.val+1)) a = value E (σ (i.val+1)) a := by
    intro a ha
    unfold value
    split
    · exact Forest.history_eq_iff.mp he _ ha
    · rfl
  simp only [table, h (branch σ y i.val (trunc i.isLt.le x)) (by rw [branch_height]; omega)]

theorem read_past (σ : ℕ → Bool) (k : ℕ) {j : ℕ} (he : D.history j = E.history j)
    (u : List (Signed (Letter n (σ 0)))) (hy : ∀ y ∈ u, y.1.height+k ≤ j) :
    readPerm (action σ D k) u = readPerm (action σ E k) u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [readPerm,readPerm,action_past σ k he a.1 (hy a (by simp)),
      ih (fun y h => hy y (List.mem_cons_of_mem _ h))]

abbrev Ports (n R k : ℕ) (σ : ℕ → Bool) :=
  (i : Fin k) → Forest n R → Fin (width n σ i.val)

def enter (H : ℕ) (v : Ports n R k σ) (D : Forest n R) : Ray (width n σ) k :=
  fun i => v i (D.history (H+i.val))

def via (H : ℕ) (l : List (Signed (Letter n (σ 0)))) (v : Ports n R k σ) :
    Ports n R k σ :=
  fun i D => readPerm (action σ D k) l (enter H v D) i

theorem enter_via (H : ℕ) (l : List (Signed (Letter n (σ 0)))) (v : Ports n R k σ)
    (D : Forest n R) (hl : ∀ a ∈ l, a.1.height < H) :
    enter H (via H l v) D = readPerm (action σ D k) l (enter H v D) := by
  funext i
  let m := i.val+1
  have hm : m ≤ k := i.isLt
  let W := D.history (H+i.val)
  have hw : W.history (H+i.val) = D.history (H+i.val) := D.history_history le_rfl
  have hp : trunc hm (enter H v W) = trunc hm (enter H v D) := by
    funext j
    change v ⟨j.val,_⟩ (W.history (H+j.val)) = v ⟨j.val,_⟩ (D.history (H+j.val))
    rw [Forest.history_eq_of_le hw (show H+j.val ≤ H+i.val from
      Nat.add_le_add_left (Nat.le_of_lt_succ j.isLt) H)]
  have hq : trunc hm (readPerm (action σ W k) l (enter H v W)) =
      trunc hm (readPerm (action σ D k) l (enter H v D)) := by
    rw [read_trunc,read_trunc,hp,read_past σ m hw l (by
      intro a ha; have := hl a ha; dsimp [m]; omega)]
  exact congrFun hq (Fin.last i.val)

end Caprace.Probe
