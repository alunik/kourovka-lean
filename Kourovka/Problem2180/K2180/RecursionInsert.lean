import K2180.RecursionChart

/-!
# Self-reference by finite-address propagation

The bridge calculation leaves positively oriented copies of the variable
as a group element. The *coordinate charts* can still have either sign.
Pasting over all finite addresses fixes the complement pointwise. Updating
an existing solution preserves its own values there.
-/
namespace K2180.Recursion
open Set
noncomputable section

variable {α β : Type*} {e : α → Chart} {t : β → Chart}

structure Setup (e : α → Chart) (t : β → Chart) : Prop where
  calls : Separated e
  terminals : Separated t
  apart : ∀ (i : α) (j : β) (x y : ℝ), e i x ≠ t j y

/-- Recursion letters followed by one terminal slot. -/
def inside (e : α → Chart) (t : β → Chart) : List α → β → Chart
  | [], j => t j
  | i :: w, j => (e i).comp (inside e t w j)

def slot (e : α → Chart) (t : β → Chart) (a : List α × β) : Chart :=
  inside e t a.1 a.2

@[simp] theorem slot_nil (e : α → Chart) (t : β → Chart) (j : β) (x : ℝ) :
    slot e t ([],j) x = t j x := rfl

@[simp] theorem slot_cons (e : α → Chart) (t : β → Chart)
    (i : α) (w : List α) (j : β) (x : ℝ) :
    slot e t (i::w,j) x = e i (slot e t (w,j) x) := rfl

theorem Setup.sep (h : Setup e t) : Separated (slot e t) := by
  rintro ⟨w,j⟩ ⟨v,k⟩ x y he
  induction w generalizing v with
  | nil =>
    cases v with
    | nil =>
      have a : j = k := h.terminals he
      rw [a]
    | cons i u => exact (h.apart i j _ _ he.symm).elim
  | cons i w ih =>
    cases v with
    | nil => exact (h.apart i k _ _ he).elim
    | cons l u =>
      rw [slot_cons,slot_cons] at he
      have a := h.calls he
      subst l
      have b := ih u ((e i).inj he)
      have bw := congrArg Prod.fst b
      have bj := congrArg Prod.snd b
      change w = u at bw
      change j = k at bj
      rw [bw,bj]

theorem Setup.hit_call (h : Setup e t) (i : α) (x : ℝ) :
    Hit (slot e t) (e i x) ↔ Hit (slot e t) x := by
  constructor
  · rintro ⟨⟨w,j⟩,y,he⟩
    cases w with
    | nil => exact (h.apart i j _ _ he.symm).elim
    | cons l v =>
      rw [slot_cons] at he
      have a := h.calls he
      subst l
      exact ⟨(v,j),y,(e i).inj he⟩
  · rintro ⟨⟨w,j⟩,y,rfl⟩
    exact ⟨(i::w,j),y,rfl⟩

structure Solution (e : α → Chart) (t : β → Chart) (p : β → Line) (q : Line) : Prop where
  call : ∀ i x, q (e i x) = e i (q x)
  terminal : ∀ j x, q (t j x) = t j (p j x)

variable {p : β → Line} {q : Line}

theorem Solution.at_slot (hq : Solution e t p q) (w : List α) (j : β) (x : ℝ) :
    q (slot e t (w,j) x) = slot e t (w,j) (p j x) := by
  induction w with
  | nil => exact hq.terminal j x
  | cons i w ih => rw [slot_cons, hq.call, ih,slot_cons]

theorem Solution.hit (hq : Solution e t p q) (x : ℝ) :
    Hit (slot e t) (q x) ↔ Hit (slot e t) x := by
  constructor
  · rintro ⟨⟨w,j⟩,y,he⟩
    refine ⟨(w,j),(p j).symm y,q.injective ?_⟩
    rw [hq.at_slot,OrderIso.apply_symm_apply,he]
  · rintro ⟨⟨w,j⟩,y,rfl⟩
    exact ⟨(w,j),p j y,(hq.at_slot w j y).symm⟩

def solve (h : Setup e t) (p : β → Line) : Line :=
  paste h.sep (fun k => p k.2)

theorem solve_on (h : Setup e t) (p : β → Line) (w : List α) (j : β) (x : ℝ) :
    solve h p (slot e t (w,j) x) = slot e t (w,j) (p j x) :=
  paste_on h.sep _ (w,j) x

theorem solve_off (h : Setup e t) (p : β → Line) {x : ℝ}
    (hx : ¬ Hit (slot e t) x) : solve h p x = x := paste_off h.sep _ hx

theorem solves (h : Setup e t) (p : β → Line) : Solution e t p (solve h p) where
  call i x := by
    by_cases hx : Hit (slot e t) x
    · obtain ⟨⟨w,j⟩,y,rfl⟩ := hx
      rw [← slot_cons, solve_on, slot_cons, solve_on]
    · rw [solve_off h p (mt (h.hit_call i x).mp hx), solve_off h p hx]
  terminal j x := solve_on h p [] j x

theorem solve_one (h : Setup e t) : solve h (fun _ => 1) = 1 := by
  ext x
  by_cases hx : Hit (slot e t) x
  · obtain ⟨⟨w,j⟩,y,rfl⟩ := hx
    rw [solve_on]
    rfl
  · exact solve_off h _ hx

/-- Revision uses the output ratio, so the baseline can act arbitrarily on
the complement of the slots. This includes fibers above infinite addresses. -/
def change (h : Setup e t) (p p' : β → Line) (q : Line) : Line :=
  solve h (fun j => p' j * (p j)⁻¹) * q

theorem change_solution (h : Setup e t) (p' : β → Line) (hq : Solution e t p q) :
    Solution e t p' (change h p p' q) where
  call i x := by
    let r := fun j => p' j * (p j)⁻¹
    change solve h r (q (e i x)) = e i (solve h r (q x))
    rw [hq.call, (solves h r).call]
  terminal j x := by
    let r := fun j => p' j * (p j)⁻¹
    change solve h r (q (t j x)) = t j (p' j x)
    rw [hq.terminal,(solves h r).terminal]
    change t j (p' j ((p j).symm (p j x))) = _
    rw [OrderIso.symm_apply_apply]

theorem change_on (h : Setup e t) (p' : β → Line) (hq : Solution e t p q)
    (w : List α) (j : β) (x : ℝ) :
    change h p p' q (slot e t (w,j) x) = slot e t (w,j) (p' j x) :=
  (change_solution h p' hq).at_slot w j x

theorem change_off (h : Setup e t) (p' : β → Line) (hq : Solution e t p q)
    {x : ℝ} (hx : ¬ Hit (slot e t) x) :
    change h p p' q x = q x := solve_off h (fun j => p' j * (p j)⁻¹) (mt (hq.hit x).mp hx)

theorem change_only (h : Setup e t) (p' : β → Line) (hq : Solution e t p q)
    {x : ℝ} (hx : ∀ w j y, slot e t (w,j) y = x → p' j = p j) :
    change h p p' q x = q x := by
  by_cases hh : Hit (slot e t) x
  · obtain ⟨⟨w,j⟩,y,rfl⟩ := hh
    rw [change_on h p' hq,hq.at_slot,hx w j y rfl]
  · exact change_off h p' hq hh

theorem change_twice (h : Setup e t) (p' p'' : β → Line) (hq : Solution e t p q) :
    change h p' p'' (change h p p' q) = change h p p'' q := by
  ext x
  by_cases hx : Hit (slot e t) x
  · obtain ⟨⟨w,j⟩,y,rfl⟩ := hx
    rw [change_on h p'' (change_solution h p' hq), change_on h p'' hq]
  · rw [change_off h p'' (change_solution h p' hq) hx, change_off h p' hq hx,
      change_off h p'' hq hx]

end
end K2180.Recursion
