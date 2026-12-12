import K2180.RecursionNormalLift

/-!
# One genuine free slot inside a full multi-terminal controller

The labels of recursive calls may vary from site to site. Their ranges
as families of normalized coordinate maps are required to coincide.
-/
namespace K2180.Recursion.Child
open Local Arena Set
open scoped Classical
noncomputable section

variable {δ γ β : Type} {e : δ → Chart} {t : β → Chart} {p : β → Line}
    {q : Line} {j : β}

theorem freeSetup (h : Setup e t) (j : β) : Setup e (fun _ : Unit => t j) where
  calls := h.calls
  terminals := fun _ _ _ _ _ => Subsingleton.elim _ _
  apart i _ := h.apart i j

theorem free_solution (h : Solution e t p q) (j : β) :
    Solution e (fun _ : Unit => t j) (single (p j)) q :=
  ⟨h.call,fun _ => h.terminal j⟩

theorem free_slot (j : β) (w : List δ) (x : ℝ) :
    slot e (fun _ : Unit => t j) (w,()) x = slot e t (w,j) x := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [slot_cons,slot_cons,ih]

def setOne (p : β → Line) (j : β) (v : Line) : β → Line := Function.update p j v

@[simp] theorem setOne_here (p : β → Line) (j : β) (v : Line) : setOne p j v j = v :=
  by simp [setOne]

theorem setOne_else (p : β → Line) (v : Line) {j k : β} (h : k ≠ j) :
    setOne p j v k = p k :=
  by simp [setOne,h]

theorem free_change (h : Setup e t) (hq : Solution e t p q) (j : β) (v : Line) :
    change (freeSetup h j) (single (p j)) (single v) q =
      change h p (setOne p j v) q := by
  ext x
  by_cases hx : Hit (slot e (fun _ : Unit => t j)) x
  · obtain ⟨⟨w,⟨⟩⟩,y,rfl⟩ := hx
    rw [change_on _ _ (free_solution hq j),free_slot j,free_slot j,change_on _ _ hq,setOne_here]
    rfl
  rw [change_off _ _ (free_solution hq j) hx]
  symm
  apply change_only _ _ hq
  intro w k y he
  by_cases hkj : k = j
  · subst k
    exact False.elim (hx ⟨(w,()),y,(free_slot j w y).trans he⟩)
  exact setOne_else _ _ hkj

theorem record_change {a : Record γ β} (ha : a.Good)
    {ℓ : Chart} (h : Setup e (fun _ : Unit => ℓ)) (j : β) (v : Line)
    (he : range e = range a.f.E) (hl : ℓ = a.f.t j) :
    change h (single (a.p j)) (single v) a.q = (a.assign (setOne a.p j v)).q := by
  subst ℓ
  rw [same_change h (freeSetup a.f.tower.toSetup j) _ _ _ he]
  exact free_change _ ha.stores.toSolution j v

variable {A : Base.Alphabet} {C U : Sites} {α : Type}
    {z z' : State A C α} {s : U.T ⊆ C.T}

namespace Normal
variable {κ ν : U.T → Type} {a : ∀ p, Record (κ p) (ν p)} {j : ∀ p, ν p}

structure Tracks (B : Normal z s δ) (a : ∀ p, Record (κ p) (ν p)) (j : ∀ p, ν p) : Prop where
  good : ∀ p, (a p).Good
  calls : ∀ p, range B.e = range (a p).f.E
  free : ∀ p, B.ℓ = (a p).f.t (j p)
  values : ∀ p, B.r p = (a p).p (j p)
  param : ∀ p, B.q p = (a p).q

theorem of_records (D F : Chart) {ℓ : Chart} (he : Separated e)
    (h : ∀ p, (a p).Good)
    (hc : ∀ p, range e = range (a p).f.E) (ht : ∀ p, ℓ = (a p).f.t (j p))
    (hr : Regular (C := U) (fun p => (a p).p (j p)))
    (hw : ∀ p x, restrict s z.value p (D x) = F ((a p).q x)) :
    ∃ B : Normal z s δ, B.D = D ∧ B.F = F ∧ B.e = e ∧ B.ℓ = ℓ ∧ B.Tracks a j := by
  have setup : Setup e (fun _ : Unit => ℓ) := by
    refine ⟨he,fun _ _ _ _ _ => Subsingleton.elim _ _,?_⟩
    intro i _ x y
    obtain ⟨p,hp⟩ := U.nonempty
    let r : U.T := ⟨p,hp⟩
    obtain ⟨k,hk⟩ := (hc r).le (mem_range_self i)
    rw [← hk,ht r]
    exact (a r).f.tower.apart k (j r) x y
  have sol (p : U.T) :
      Solution e (fun _ : Unit => ℓ) (single ((a p).p (j p))) (a p).q := by
    rw [ht p]
    exact (free_solution (h p).stores.toSolution (j p)).reindex (hc p).le
  exact ⟨⟨D,F,e,ℓ,setup,fun p => (a p).q,fun p => (a p).p (j p),hr,hw,sol⟩,
    rfl,rfl,rfl,rfl,⟨h,hc,ht,fun _ => rfl,fun _ => rfl⟩⟩

variable {B : Normal z s δ} {B' : Normal z' s δ}

def entries (a : ∀ p, Record (κ p) (ν p)) (j : ∀ p, ν p) (v : U.T → Line)
    (p : U.T) := setOne (a p).p (j p) (v p)

def revised (a : ∀ p, Record (κ p) (ν p)) (j : ∀ p, ν p) (v : U.T → Line)
    (p : U.T) := (a p).assign (entries a j v p)

theorem Tracks.change (h : B.Tracks a j) (v : U.T → Line) (p : U.T) :
    B.newQ v p = (revised a j v p).q := by
  unfold newQ
  rw [h.values,h.param]
  exact record_change (h.good p) B.setup (j p) (v p) (h.calls p) (h.free p)

theorem Tracks.assign (h : B.Tracks a j) (v : U.T → Line) (hv : Regular (C := U) v) :
    (B.assign v hv).Tracks (revised a j v) j where
  good p := (h.good p).terminal_change _
  calls := h.calls
  free := h.free
  values p := (setOne_here (a p).p (j p) (v p)).symm
  param := h.change v

theorem Tracks.program (h : B.Tracks a j) (v : U.T → Line) (p : U.T) :
    B.binding.program v p =
      B.F.put ((revised a j v p).q * (a p).q⁻¹) * restrict s z.value p := by
  rw [B.program_eq,h.change,h.param]

theorem Tracks.enlarge (h : B.Tracks a j) {L : Cover} (l : Above B B' L)
    {a' : ∀ p, Record (κ p) (ν p)} (ha : ∀ p, Record.Lift (a p) (a' p) L.toEnlargement) :
    B'.Tracks a' j where
  good p := (h.good p).enlarge (ha p)
  calls p := Enlargement.same_ranges l.call (ha p).calls (h.calls p)
  free p := by
    have e := l.free
    rw [h.free p] at e
    exact Enlargement.chart_eq e ((ha p).slots (j p))
  values p := by
    have e := l.values p
    rw [h.values p] at e
    exact DFunLike.ext _ _ (congrFun (L.unique e ((ha p).entries (j p))))
  param p := by
    have e := l.stored p
    rw [h.param p] at e
    exact DFunLike.ext _ _ (congrFun (L.unique e (ha p).param))

#print axioms of_records
#print axioms Tracks.assign
#print axioms Tracks.enlarge
end Normal

end
end K2180.Recursion.Child
