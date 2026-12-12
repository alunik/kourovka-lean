import Caprace.MarkedPath

noncomputable section
open scoped Classical
namespace Caprace.Spine
open Schreier Probe

variable {n R H t k l : ℕ} {σ : ℕ → Bool} {D E W W' : Forest n R}

theorem act_digit (D : Forest n R) (y : Alpha n H σ) (x : Ray (width n σ) k)
    (i : Fin k) (hi : H+i.val ≤ R) :
    act σ H D k y x i =
      (coord n (σ i.val) (σ (i.val+1)) (D (addr hi y (trunc i.isLt.le x)))).1 (x i) := by
  have hh : (branch σ y.val i.val (trunc i.isLt.le x)).height ≤ R :=
    (addr hi y (trunc i.isLt.le x)).bound
  rw [act, action_digit]
  simp only [table,value,dite_eq_left hh]
  rfl

theorem post_digit (D : Forest n R) (e : Signed (Alpha n H σ)) (x : Ray (width n σ) k)
    (i : Fin k) (hi : H+i.val ≤ R) :
    post (act σ H D k) e x i =
      oracle e.2 (coord n (σ i.val) (σ (i.val+1)) (D (addr hi e.1
        (pos (act σ H D i.val) e (trunc i.isLt.le x))))).1 (x i) := by
  obtain ⟨y,b⟩ := e
  cases b
  · exact act_digit D y x i hi
  · have he := act_digit D y ((act σ H D k y).symm x) i hi
    rw [Equiv.apply_symm_apply] at he
    have ht : trunc i.isLt.le ((act σ H D k y).symm x) =
        pos (act σ H D i.val) (y,true) (trunc i.isLt.le x) :=
      action_trunc_inv σ D y.val _ x
    rw [ht] at he
    exact (Equiv.eq_symm_apply _).mpr he.symm

theorem act_history (h : D.history (H+k) = E.history (H+k)) :
    act σ H D k = act σ H E k := by
  funext y
  apply Equiv.ext
  intro x
  funext i
  rw [act,act,action_digit,action_digit]
  have hlt : (branch σ y.val i.val (trunc i.isLt.le x)).height < H+k := by
    rw [branch_height]
    exact Nat.add_lt_add_of_le_of_lt y.property i.isLt
  unfold table value
  split
  · rename_i hi
    rw [Forest.history_eq_iff.mp h ⟨σ (i.val+1),σ i.val,_,hi⟩ hlt]
  · rfl

def query (D : Forest n R) (ht : H+t ≤ R) (x : Ray (width n σ) t)
    (a : Word n H σ) (e : Signed (Alpha n H σ)) : Address n R :=
  addr ht e.1 (pos (act σ H D t) e (readPerm (act σ H D t) a x))

theorem post_congr (e : Signed (Alpha n H σ)) (x : Ray (width n σ) k)
    (hk : H+k ≤ R) (h : ∀ (i : Fin k) (hi : H+i.val ≤ R),
      let a := addr hi e.1 (pos (act σ H D i.val) e (trunc i.isLt.le x))
      D a = E a) :
    post (act σ H D k) e x = post (act σ H E k) e x := by
  obtain ⟨y,b⟩ := e
  have hf (z : Ray (width n σ) k)
      (hz : z = pos (act σ H D k) (y,b) x) :
      act σ H D k y z = act σ H E k y z := by
    funext i
    have hi : H+i.val ≤ R := by omega
    rw [act_digit _ _ _ _ hi,act_digit _ _ _ _ hi,hz,trunc_pos]
    rw [show D (addr hi y (pos (act σ H D i.val) (y,b) (trunc i.isLt.le x))) = _
      from h i hi]
  cases b
  · exact hf x rfl
  · apply (act σ H E k y).eq_symm_apply.mpr
    change act σ H E k y ((act σ H D k y).symm x) = x
    rw [← hf ((act σ H D k y).symm x) rfl,Equiv.apply_symm_apply]

theorem read_congr (U : Word n H σ) (x : Ray (width n σ) k) (hk : H+k ≤ R)
    (h : ∀ (i : Fin k) (hi : H+i.val ≤ R) a e b, U = a ++ e::b →
      let q := query D hi (trunc i.isLt.le x) a e
      D q = E q) :
    readPerm (act σ H D k) U x = readPerm (act σ H E k) U x := by
  induction U generalizing x with
  | nil => rfl
  | cons e U ih =>
    have he : post (act σ H D k) e x = post (act σ H E k) e x :=
      post_congr e x hk (fun i hi => h i hi [] e U rfl)
    change readPerm (act σ H D k) U (post (act σ H D k) e x) =
      readPerm (act σ H E k) U (post (act σ H E k) e x)
    rw [← he]
    apply ih
    intro i hi a f b hu
    rw [trunc_post]
    exact h i hi (e::a) f b (by rw [hu]; rfl)

end Caprace.Spine
