import K2085.AttachBase
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace K2085.Attach

variable {α V Q J : Type} {w : Word α} {N : ℕ} [Fintype J]

/-- There is a separate copy at every positive edge. We leave the copies
indexed by marked edges unmodified. -/
abbrev Vertex (α V Q : Type) := V ⊕ ((α × V) × Q)

def vi (α Q : Type) (s : V × Phase w) : Vertex α V Q × Phase w :=
  (Sum.inl s.1, s.2)

def qi (e : α × V) (s : Q × Phase w) : Vertex α V Q × Phase w :=
  (Sum.inr (e,s.1), s.2)

theorem qi_inj (e : α × V) : Function.Injective (qi (w := w) (Q := Q) e) := by
  rintro ⟨r,i⟩ ⟨s,j⟩
  simp [qi]

variable (S : Seed w V) (R : AttachRegular w N Q J) (q : Q)

/-- Edges that can be cut without disturbing the marked path. -/
def free (e : α × V) : Prop := ∀ i, e ≠ EdgeAt w S.p (S.mark i,i)

def switch (x : α) : Vertex α V Q → Vertex α V Q
  | Sum.inl v => if free S (x,v) then Sum.inr ((x,v),q) else Sum.inl v
  | Sum.inr (e,r) =>
      if x = e.1 ∧ r = q ∧ free S e then Sum.inl e.2 else Sum.inr (e,r)

theorem switch_inv (x : α) : Function.Involutive (switch S q x) := by
  rintro (v|⟨⟨y,v⟩,r⟩)
  · by_cases h : free S (x,v) <;> simp [switch,h]
  by_cases h : x = y ∧ r = q ∧ free S (y,v)
  · obtain ⟨rfl,rfl,hf⟩ := h
    simp [switch,hf]
  · simp [switch,h]

def perm (x : α) : Equiv.Perm (Vertex α V Q) :=
  (Equiv.sumCongr (S.p x) (Equiv.prodCongr (Equiv.refl (α × V)) (R.p x))) *
    (⟨switch S q x, switch S q x, switch_inv S q x, switch_inv S q x⟩ :
      Equiv.Perm (Vertex α V Q))

theorem perm_left (x : α) (v : V) :
    perm S R q x (Sum.inl v) =
    if free S (x,v) then Sum.inr ((x,v),R.p x q) else Sum.inl (S.p x v) := by
  rw [perm, Equiv.Perm.mul_apply]
  change Equiv.sumCongr _ _ (switch S q x (Sum.inl v)) = _
  rw [switch]
  split <;> rfl

theorem perm_left_symm (x : α) (v : V) :
    (perm S R q x).symm (Sum.inl v) =
    if free S (x,(S.p x).symm v) then Sum.inr ((x,(S.p x).symm v),q)
    else Sum.inl ((S.p x).symm v) := rfl

theorem perm_right (x : α) (e : α × V) (r : Q) (h : (x,r) ≠ (e.1,q)) :
    perm S R q x (Sum.inr (e,r)) = Sum.inr (e,R.p x r) := by
  rw [perm, Equiv.Perm.mul_apply]
  change Equiv.sumCongr _ _ (switch S q x (Sum.inr (e,r))) = _
  rw [switch, ite_eq_right (fun ht => h (Prod.ext ht.1 ht.2.1))]
  rfl

theorem perm_right_symm (x : α) (e : α × V) (r : Q)
    (h : (x,(R.p x).symm r) ≠ (e.1,q)) :
    (perm S R q x).symm (Sum.inr (e,r)) = Sum.inr (e,(R.p x).symm r) := by
  apply (perm S R q x).injective
  rw [Equiv.apply_symm_apply, perm_right S R q x e _ h, Equiv.apply_symm_apply]

theorem advance_left (s : V × Phase w) :
    adv w (perm S R q) (vi α Q s) =
      if free S (EdgeAt w S.p s) then
        qi (EdgeAt w S.p s)
          (if (rhs w s.2).2 then R.p (rhs w s.2).1 q else q, nxt w s.2)
      else vi α Q (adv w S.p s) := by
  change (step (perm S R q) (rhs w s.2) (Sum.inl s.1), nxt w s.2) = _
  cases h : (rhs w s.2).2
  · simp only [step,h,Bool.false_eq_true, ↓reduceIte,perm_left_symm,
      EdgeAt,adv,Equiv.coe_fn_mk,vi,qi]
    split <;> rfl
  · simp only [step,h,↓reduceIte,perm_left,EdgeAt,adv,Equiv.coe_fn_mk,vi,qi]
    split <;> rfl

/-- Outside the single selected edge in a copy the regular action is unchanged. -/
theorem advance_right (e : α × V) (s : Q × Phase w)
    (h : EdgeAt w R.p s ≠ (e.1,q)) :
    adv w (perm S R q) (qi e s) = qi e (adv w R.p s) := by
  change (step (perm S R q) (rhs w s.2) (Sum.inr (e,s.1)), nxt w s.2) =
    (Sum.inr (e, step R.p (rhs w s.2) s.1), nxt w s.2)
  cases hi : (rhs w s.2).2
  · simp only [EdgeAt,adv,Equiv.coe_fn_mk,step,hi,Bool.false_eq_true,↓reduceIte] at h ⊢
    rw [perm_right_symm S R q _ e _ h]
  · simp only [EdgeAt,step,hi,↓reduceIte] at h ⊢
    rw [perm_right S R q _ e _ h]

theorem state_right_glue (e : α × V) (r : Q) (h : r ≠ q) (i : Phase w) :
    StateAt w (perm S R q) (Sum.inr (e,r)) i = qi e (StateAt w R.p r i) := by
  have hn : ((rhs w i).1,r) ≠ (e.1,q) := fun he => h (congrArg Prod.snd he)
  unfold StateAt
  rw [perm_right S R q _ e _ hn]
  split <;> rfl

theorem marked (i : Phase w) :
    step (perm S R q) (rhs w i) (Sum.inl (S.mark i)) = Sum.inl (S.mark (nxt w i)) := by
  have h := advance_left S R q (S.mark i,i)
  rw [ite_eq_right (fun h => h i rfl)] at h
  rw [← S.follows i]
  exact congrArg Prod.fst h

def joinedWindow (hne : w ≠ []) (hg : Good w (fun _ => True)) :
    Window w (Vertex α V Q) where
  p := perm S R q
  live s := s.1 ≠ Sum.inl (S.mark s.2)
  stable := by
    intro s
    change step (perm S R q) (rhs w s.2) s.1 ≠ Sum.inl (S.mark (nxt w s.2)) ↔ _
    rw [← marked S R q]
    exact not_congr (step (perm S R q) (rhs w s.2)).injective.eq_iff
  good := by
    rintro (v|u)
    · simpa only [ne_eq,Sum.inl.injEq] using S.good v
    · simpa only [ne_eq,reduceCtorEq,not_false_eq_true] using hg
  outside := by
    rintro (v|u)
    · obtain ⟨i,h⟩ := S.outside v
      exact ⟨i, fun he => h (Sum.inl.inj he)⟩
    · exact ⟨⟨0,List.length_pos_of_ne_nil hne⟩, by simp⟩
  missed := by
    let i : Phase w := ⟨0,List.length_pos_of_ne_nil hne⟩
    exact ⟨Sum.inl (S.mark i),i,fun h => h rfl⟩

end K2085.Attach
