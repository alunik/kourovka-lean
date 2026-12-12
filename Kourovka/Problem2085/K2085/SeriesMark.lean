import K2085.SeriesCuts
import Mathlib.Logic.Equiv.Fintype

set_option autoImplicit false
noncomputable section
namespace K2085.Series
variable {α : Type} {w : Word α}

abbrev Sheets (w : Word α) := Set (Phase w)

def mark (i : Phase w) : Sheets w := {j | Same i j}

theorem mark_eq {i j : Phase w} : mark i = mark j ↔ Same i j := by
  constructor
  · intro e
    have h : j ∈ mark j := Or.inl rfl
    rw [← e] at h
    exact h
  · intro h
    ext k
    exact ⟨same_trans (same_symm h), same_trans h⟩

theorem outside (hm : MinimalCuts w) (hbig : ∃ a, 2 < occ w a) (v : Sheets w) :
    ∃ i, v ≠ mark i := by
  classical
  obtain ⟨a,ha⟩ := hbig
  let d : Letter α := (a,true)
  by_contra! h
  have sub : Set.Subsingleton {k : Phase w | Inc d k} := by
    intro i hi j hj
    exact same_inc_big hm d hi hj ha (mark_eq.mp ((h i).symm.trans (h j)))
  have le : occ w d.1 ≤ Set.ncard {k : Phase w | Inc d k} := by
    rw [← inc_eq hm]
    exact hm d (fun x => decide (x = d)) (by simp [(not_bar d).symm])
  have hc := le.trans (Set.ncard_le_one_iff_subsingleton.mpr sub)
  exact ha.not_ge (hc.trans (by decide))

theorem good (hne : w ≠ []) (hcy : FreeGroup.IsCyclicallyReduced w)
    (hm : MinimalCuts w) (hd : ∀ a : α, 2 ≤ occ w a) (v : Sheets w) :
    Good w (fun k => v ≠ mark k) := by
  by_cases h : ∃ i, v = mark i
  · obtain ⟨i,rfl⟩ := h
    have e : (fun k : Phase w => mark i ≠ mark k) = (fun k => ¬Same i k) := by
      funext k
      simp only [ne_eq, mark_eq]
    rw [e]
    exact ⟨noBridge_del hm hd i, noCut_del hm hd i⟩
  · have e : (fun k : Phase w => v ≠ mark k) = (fun _ => True) := by
      funext k
      exact propext (iff_true_intro (fun he => h ⟨k,he⟩))
    rw [e]
    exact full_good w hne hcy hm hd

variable {x : α}

def endpoint (b : Bool) (i : AtGen w x) : Phase w :=
  if (rhs w i.val).2 = b then i.val else nxt w i.val

theorem endpoint_eq (i : AtGen w x) (b : Bool) (h : (rhs w i.val).2 = b) :
    rhs w i.val = (x,b) :=
  Prod.ext i.property h

theorem endpoint_flip (i : AtGen w x) (b : Bool) (h : (rhs w i.val).2 ≠ b) :
    lhs w (nxt w i.val) = (x,b) := by
  rw [lhs_nxt]
  have e : (!(rhs w i.val).2) = b := by cases b <;> simp_all
  exact Prod.ext i.property e

theorem endpoint_inc (b : Bool) (i : AtGen w x) : Inc (x,b) (endpoint b i) := by
  unfold endpoint
  split
  · exact Or.inr (endpoint_eq i b ‹_›)
  · exact Or.inl (endpoint_flip i b ‹_›)

theorem endpoint_inj (hm : MinimalCuts w) (b : Bool) :
    Function.Injective (endpoint (w:=w) (x:=x) b) := by
  intro i j e
  apply Subtype.ext
  unfold endpoint at e
  by_cases hi : (rhs w i.val).2 = b <;> by_cases hj : (rhs w j.val).2 = b <;>
    simp only [hi,hj,ite_true,ite_false] at e
  · exact e
  · have f := endpoint_flip j b hj
    rw [← e] at f
    exact (turn_ne hm i.val (f.trans (endpoint_eq i b hi).symm)).elim
  · have f := endpoint_flip i b hi
    rw [e] at f
    exact (turn_ne hm j.val (f.trans (endpoint_eq j b hj).symm)).elim
  · exact (nxt w).injective e


theorem extends_gen (hm : MinimalCuts w) (a : α) :
    ∃ σ : Equiv.Perm (Sheets w), ∀ i : AtGen w a,
      σ (mark (endpoint true i)) = mark (endpoint false i) := by
  classical
  by_cases big : 2 < occ w a
  · have inj (b : Bool) :
        Function.Injective (fun i : AtGen w a => mark (endpoint b i)) := by
      intro i j e
      exact endpoint_inj hm b (same_inc_big hm (a,b) (endpoint_inc b i) (endpoint_inc b j)
        big (mark_eq.mp e))
    exact Equiv.Perm.exists_extending_pair _ _ (inj true) (inj false)
  · by_cases h : Nonempty (AtGen w a)
    · obtain ⟨i⟩ := h
      have eq (b : Bool) (j : AtGen w a) : mark (endpoint b j) = mark (endpoint b i) :=
        mark_eq.mpr (same_inc_two hm (a,b) (endpoint_inc b j) (endpoint_inc b i)
          (le_of_not_gt big))
      refine ⟨Equiv.swap (mark (endpoint true i)) (mark (endpoint false i)), fun j => ?_⟩
      rw [eq true j, eq false j, Equiv.swap_apply_left]
    exact ⟨1, fun j => (h ⟨j⟩).elim⟩

theorem follows_exists (hm : MinimalCuts w) :
    ∃ p : α → Equiv.Perm (Sheets w), ∀ i : Phase w,
       step p (rhs w i) (mark i) = mark (nxt w i) := by
  classical
  choose p hp using extends_gen hm
  refine ⟨p, fun i => ?_⟩
  have e := hp (rhs w i).1 ⟨i,rfl⟩
  cases h : (rhs w i).2
  · simp only [endpoint,h,Bool.false_eq_true,ite_false,ite_true] at e
    simp only [step,h,Bool.false_eq_true,ite_false]
    exact (p _).symm_apply_eq.mpr e.symm
  · simp [step,h]
    simpa [endpoint,h] using e


/-- Distinct series classes cannot cross the same two-edge separation. -/
theorem pinned (hm : MinimalCuts w) (hd : ∀ a, 2 ≤ occ w a)
    {i j : Phase w} (ne : i ≠ j) (eq : mark i = mark j)
    {u v : Phase w} (eu : Inc (lhs w i) u) (ev : Inc (rhs w i) v)
    (uv : mark u = mark v) : mark u = mark i := by
  by_contra h
  obtain ⟨c,hc⟩ := Or.resolve_left (mark_eq.mp eq) ne
  have hne (k : Phase w) (hk : mark k = mark u) : c (lhs w k) = c (rhs w k) := by
    by_contra e
    rcases (hc k).mp e with rfl | rfl
    · exact h hk.symm
    · exact h (hk.symm.trans eq.symm)
  have el := hne u rfl
  have er := hne v uv.symm
  have sep : c (lhs w i) ≠ c (rhs w i) := (hc i).mpr (Or.inl rfl)
  have e1 : c (lhs w u) = c (lhs w i) := by
    rcases eu with e|e
    · rw [e]
    · exact el.trans (congrArg c e)
  have e2 : c (lhs w v) = c (rhs w i) := by
    rcases ev with e|e
    · rw [e]
    · exact er.trans (congrArg c e)
  have hneuv : u ≠ v := by
    rintro rfl
    exact sep (e1.symm.trans e2)
  obtain ⟨d,hd'⟩ := Or.resolve_left (mark_eq.mp uv) hneuv
  let t := if c (lhs w j) = c (lhs w i) then d (lhs w j) else d (rhs w j)
  let a := fun x => if c x = c (lhs w i) then d x else t
  have nj : ¬Cross a j := by
    have e : c (lhs w j) ≠ c (rhs w j) := (hc j).mpr (Or.inr rfl)
    unfold Cross a t
    grind
  have nu : Cross a u := by
    have e : d (lhs w u) ≠ d (rhs w u) := (hd' u).mpr (Or.inl rfl)
    change a (lhs w u) ≠ a (rhs w u)
    simp only [a,← el,e1,ite_true]
    exact e
  have nv : ¬Cross a v := by
    apply not_not.mpr
    simp [a,← er,e2,sep.symm]
  have sub (k : Phase w) (hk : Cross a k) : k = i ∨ k = u := by
    by_cases ec : Cross c k
    · rcases (hc k).mp ec with rfl | rfl
      · exact Or.inl rfl
      · exact (nj hk).elim
    have cc : c (lhs w k) = c (rhs w k) := not_not.mp ec
    have ed : Cross d k := by
      by_contra bad
      have dd : d (lhs w k) = d (rhs w k) := not_not.mp bad
      exact hk (by simp [a,cc,dd])
    rcases (hd' k).mp ed with rfl | rfl
    · exact Or.inr rfl
    · exact (nv hk).elim
  have ni : Cross a i := by
    by_contra bad
    exact no_one hm hd a u nu (fun k hk => (sub k hk).resolve_left (by
      rintro rfl; exact bad hk))
  exact h (mark_eq.mpr (Or.inr ⟨a, fun k => ⟨fun hk => (sub k hk).symm, by
    rintro (rfl|rfl) <;> assumption⟩⟩))
end K2085.Series
