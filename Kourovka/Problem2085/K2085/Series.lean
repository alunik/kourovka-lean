import K2085.SeriesShift
import K2085.SeriesMark
import Mathlib.Data.List.Rotate

set_option autoImplicit false
noncomputable section
namespace K2085.Series

variable {α : Type} {w : Word α} {p : α → Equiv.Perm (Sheets w)}

def Follows (w : Word α) (p : α → Equiv.Perm (Sheets w)) : Prop :=
  ∀ i : Phase w, step p (rhs w i) (mark i) = mark (nxt w i)

def Blocked (w : Word α) (p : α → Equiv.Perm (Sheets w)) (v : Sheets w) (i : Phase w) : Prop :=
  ∀ n : ℕ, ∃ j : Phase w, EdgeAt w p ((adv w p ^ n) (v,i)) = EdgeAt w p (mark j,j)

variable {v : Sheets w} {i j : Phase w}

theorem onward (h : Blocked w p v i) :
    Blocked w p (step p (rhs w i) v) (nxt w i) := by
  intro n
  have he := h (n+1)
  rw [pow_succ, Equiv.Perm.mul_apply] at he
  exact he

theorem arrive (hf : Follows w p) (h : Blocked w p v i) (ho : v ≠ mark i)
    (j : Phase w) : ∃ u, Blocked w p u j ∧ u ≠ mark j := by
  have aux (n : ℕ) : ∃ u, Blocked w p u ((nxt w ^ n) i) ∧ u ≠ mark ((nxt w ^ n) i) := by
    induction n with
    | zero => exact ⟨v,h,ho⟩
    | succ n ih =>
      obtain ⟨u,hu,ne⟩ := ih
      rw [pow_succ', Equiv.Perm.mul_apply]
      refine ⟨_,onward hu,?_⟩
      rw [← hf]
      exact fun e => ne ((step p _).injective e)
  obtain ⟨n,he⟩ := reaches i j
  rw [← he]
  exact aux n

theorem back_step (x : Letter α) (v : Sheets w) :
    step p (bar x) (step p x v) = v := by
  rcases x with ⟨a,b⟩
  cases b <;> simp [step,bar]

theorem edge_cases (hf : Follows w p) (h : Blocked w p v i) :
    ∃ j : Phase w,
      (rhs w i = rhs w j ∧ v = mark j ∧ step p (rhs w i) v = mark (nxt w j)) ∨
      (rhs w i = bar (rhs w j) ∧ v = mark (nxt w j) ∧ step p (rhs w i) v = mark j) := by
  obtain ⟨j,e⟩ := h 0
  have ht := congrArg Prod.fst e
  change (rhs w i).1 = (rhs w j).1 at ht
  have hv : (if (rhs w i).2 then v else step p (rhs w i) v) =
      (if (rhs w j).2 then mark j else step p (rhs w j) (mark j)) := congrArg Prod.snd e
  refine ⟨j,?_⟩
  by_cases he : (rhs w i).2 = (rhs w j).2
  · have eq : rhs w i = rhs w j := Prod.ext ht he
    rw [eq] at hv ⊢
    have ev : v = mark j := by
      split at hv
      · exact hv
      · exact (step p _).injective hv
    exact Or.inl ⟨rfl,ev,by rw [ev,hf]⟩
  · have he' : (rhs w i).2 = (!(rhs w j).2) := by grind
    have eq : rhs w i = bar (rhs w j) := Prod.ext ht he'
    right
    refine ⟨eq,?_⟩
    rw [eq] at hv ⊢
    have back : step p (bar (rhs w j)) (mark (nxt w j)) = mark j := by
      rw [← hf, back_step]
    have ev : v = mark (nxt w j) := by
      rw [hf] at hv
      cases e' : (rhs w j).2
      · simpa [bar,e'] using hv
      · have ex : step p (bar (rhs w j)) v = mark j := by simpa [bar,e'] using hv
        exact (step p _).injective (ex.trans back.symm)
    exact ⟨ev,ev.symm ▸ back⟩

theorem departure (hf : Follows w p) (h : Blocked w p v i) :
    ∃ j : Phase w, v = mark j ∧ Inc (rhs w i) j := by
  obtain ⟨j,⟨e,f,_⟩|⟨e,f,_⟩⟩ := edge_cases hf h
  · exact ⟨j,f,Or.inr e.symm⟩
  · exact ⟨nxt w j,f,Or.inl (by rw [lhs_nxt,e])⟩

theorem arrival (hf : Follows w p) (h : Blocked w p v i) :
    ∃ j : Phase w, step p (rhs w i) v = mark j ∧ Inc (lhs w (nxt w i)) j := by
  obtain ⟨j,⟨e,_,f⟩|⟨e,_,f⟩⟩ := edge_cases hf h
  · exact ⟨nxt w j,f,Or.inl (by rw [lhs_nxt,lhs_nxt,e])⟩
  · exact ⟨j,f,Or.inr (by rw [lhs_nxt,e,bar_bar])⟩

theorem escape_pair (hm : MinimalCuts w) (hd : ∀ a, 2 ≤ occ w a)
    (hf : Follows w p) (h : Blocked w p v i) (ho : v ≠ mark i)
    {u t : Phase w} (ne : u ≠ t) (e : mark u = mark t) : False := by
  obtain ⟨y,hy,ny⟩ := arrive hf h ho ((nxt w).symm u)
  obtain ⟨a,ha,ia⟩ := arrival hf hy
  obtain ⟨b,hb,ib⟩ := departure hf (onward hy)
  rw [Equiv.apply_symm_apply] at ia ib
  have eq := pinned hm hd ne e ia ib (ha.symm.trans hb)
  have he := hf ((nxt w).symm u)
  rw [Equiv.apply_symm_apply] at he
  exact ny ((step p _).injective ((ha.trans eq).trans he.symm))


section Circle
open scoped Fin.NatCast
variable [NeZero w.length]
variable (hf : Follows w p) (hm : MinimalCuts w)
    (hinj : Function.Injective (mark (w:=w)))

include hf hm hinj

theorem forward (h : Blocked w p (mark j) i) (e : rhs w i = rhs w j) (n : ℕ) :
    Blocked w p (mark (j + (n : Phase w))) (i + (n : Phase w)) ∧
      rhs w (i + (n : Phase w)) = rhs w (j + (n : Phase w)) := by
  induction n with
  | zero => simpa using And.intro h e
  | succ n ih =>
    have b := onward ih.1
    rw [ih.2,hf] at b
    rw [Nat.cast_succ, ← add_assoc, ← add_assoc]
    rw [show i + (n : Phase w) + 1 = nxt w (i + (n : Phase w)) from
        (finRotate_apply _).symm, show j + (n : Phase w) + 1 = nxt w (j + (n : Phase w)) from
        (finRotate_apply _).symm]
    obtain ⟨k,hk,g⟩ := departure hf b
    have he := hinj hk
    subst k
    refine ⟨b,?_⟩
    rcases g with g|g
    · rw [lhs_nxt, ← ih.2, ← lhs_nxt] at g
      exact (turn_ne hm _ g).elim
    · exact g.symm

theorem backward (h : Blocked w p (mark j) i) (e : rhs w i = lhs w j) (n : ℕ) :
    Blocked w p (mark (j - (n : Phase w))) (i + (n : Phase w)) ∧
      rhs w (i + (n : Phase w)) = lhs w (j - (n : Phase w)) := by
  induction n with
  | zero => simpa using And.intro h e
  | succ n ih =>
    have b := onward ih.1
    have rev (k : Phase w) : step p (lhs w k) (mark k) = mark ((nxt w).symm k) := by
      rw [rhs_prev]
      have eq := hf ((nxt w).symm k)
      rw [Equiv.apply_symm_apply] at eq
      rw [← eq, back_step]
    rw [ih.2,rev] at b
    rw [Nat.cast_succ, ← add_assoc, ← sub_sub]
    rw [show i + (n : Phase w) + 1 = nxt w (i + (n : Phase w)) from
        (finRotate_apply _).symm,
        show j - (n : Phase w) - 1 = (nxt w).symm (j - (n : Phase w)) from
        (finRotate_symm_apply _).symm]
    obtain ⟨k,hk,g⟩ := departure hf b
    have he := hinj hk
    subst k
    refine ⟨b,?_⟩
    rcases g with g|g
    · exact g.symm
    · have ne := turn_ne hm (nxt w (i + (n : Phase w)))
      rw [lhs_nxt,ih.2,rhs_prev,bar_bar] at ne
      exact (ne g).elim

theorem circle_back (h : Blocked w p (mark j) 0) (e : rhs w 0 = lhs w j) : False := by
  let n := j.val / 2
  have he := (backward hf hm hinj h e n).2
  rw [zero_add] at he
  have split : j.val = n + n ∨ j.val = n+1 + n := by unfold n; omega
  rcases split with eq | eq
  · have ej : j = (n : Phase w) + n := by
      have en := congrArg (fun a : ℕ => (a : Phase w)) eq
      simpa using en
    rw [ej, add_sub_cancel_right] at he
    exact turn_ne hm _ he.symm
  · have ej : j = nxt w (n : Phase w) + n := by
      have en := congrArg (fun a : ℕ => (a : Phase w)) eq
      rw [show nxt w (n : Phase w) = (n : Phase w) + 1 from finRotate_apply _]
      simpa using en
    rw [ej, add_sub_cancel_right,lhs_nxt] at he
    exact not_bar _ he

theorem circle_fwd (hr : RootFree (FreeGroup.mk w))
    (h : Blocked w p (mark j) 0) (e : rhs w 0 = rhs w j) (hj : j ≠ 0) : False := by
  apply rootFree_shift hr j (by
    by_contra! bad
    exact hj (Fin.ext (Nat.eq_zero_of_le_zero bad)))
  rw [← List.rotate_eq_drop_append_take j.isLt.le]
  apply List.ext_getElem (List.length_rotate _ _)
  intro k hk hk'
  rw [List.getElem_rotate]
  have he := (forward hf hm hinj h e k).2
  rw [zero_add, add_comm] at he
  have ek : (k : Phase w) = ⟨k,hk'⟩ := Fin.ext (Fin.val_cast_of_lt hk')
  rw [ek] at he
  exact he.symm

end Circle

theorem escapes (hm : MinimalCuts w) (hd : ∀ a, 2 ≤ occ w a)
    (hr : RootFree (FreeGroup.mk w)) (hf : Follows w p)
    (s : Sheets w × Phase w) (off : s.1 ≠ mark s.2) :
    ∃ n : ℕ, ∀ i, EdgeAt w p ((adv w p ^ n) s) ≠ EdgeAt w p (mark i, i) := by
  classical
  rcases s with ⟨v,i⟩
  by_contra! h
  have hb : Blocked w p v i := h
  have hinj : Function.Injective (mark (w:=w)) := by
    intro u t e
    by_contra ne
    exact escape_pair hm hd hf hb off ne e
  let : NeZero w.length := i.neZero
  obtain ⟨y,hy,ny⟩ := arrive hf hb off 0
  obtain ⟨j,rfl,he⟩ := departure hf hy
  rcases he with he|he
  · exact circle_back hf hm hinj hy he.symm
  · exact circle_fwd hf hm hinj hr hy he.symm (fun e => ny (congrArg mark e))

end K2085.Series
namespace K2085
variable {α : Type}

theorem seed_exists [Fintype α] (w : Word α) (hne : w ≠ [])
    (hcy : FreeGroup.IsCyclicallyReduced w) (hroot : RootFree (FreeGroup.mk w))
    (hmin : MinimalCuts w) (hdeg : ∀ a : α, 2 ≤ occ w a) (hbig : ∃ a : α, 2 < occ w a) :
    ∃ V : Type, ∃ _ : Fintype V, Nonempty (Seed w V) := by
  classical
  obtain ⟨p,hp⟩ := Series.follows_exists hmin
  exact ⟨Series.Sheets w, Fintype.ofFinite _, ⟨{
    p := p
    mark := Series.mark
    follows := hp
    outside := Series.outside hmin hbig
    good := Series.good hne hcy hmin hdeg
    escapes := Series.escapes hmin hdeg hroot hp
  }⟩⟩
end K2085
