import Kohl.Basic

/-! Arithmetic rows for the finite list of rules. -/
namespace Kohl.Encoding
open Tag

/-- A residue class in one of the seven states. -/
structure Row where
  tag : Tag
  m : ℤ
  r : ℤ
  nonneg : 0 ≤ r
  small : r < m
  bound : m ≤ 30

def Row.atIndex (a : Row) (u : ℤ) : Node := (a.tag, a.m * u + a.r)

private def rowCode (a : Row) :
    Tag × Set.Icc (0 : ℤ) 30 × Set.Icc (0 : ℤ) 30 :=
  (a.tag, ⟨a.m, by have := a.nonneg; have := a.small; exact ⟨by omega, a.bound⟩⟩,
    ⟨a.r, a.nonneg, a.small.le.trans a.bound⟩)

instance : Finite Row := by
  apply Finite.of_injective rowCode
  rintro ⟨t,m,r,_,_,_⟩ ⟨t',m',r',_,_,_⟩ h
  simp [rowCode, Subtype.ext_iff] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  rfl

def whole (t : Tag) : Row := ⟨t,1,0,by decide,by decide,by decide⟩

@[simp] theorem whole_at (t : Tag) (u : ℤ) :
    (whole t).atIndex u = (t,u) := by simp [Row.atIndex, whole]

private def multiple (t : Tag) (m : ℤ) (h : 0 < m) (h' : m ≤ 30) : Row :=
  ⟨t,m,0,le_rfl,h,h'⟩

private def modRow (t : Tag) (x : ℤ) : Row :=
  ⟨t,30,x % 30,by omega,by omega,by decide⟩

private theorem modRow_at (t : Tag) (x : ℤ) :
    (modRow t x).atIndex (x / 30) = (t,x) := by
  simp only [modRow, Row.atIndex, Prod.mk.injEq, true_and]
  omega

/-- Each edge sits on a whole pair of rows matched with the same quotient.
The guarded rules use period 30. The shifted rule never crosses a boundary. -/
theorem edge_rows {x y : Node} (h : Edge x y) :
    ∃ a b : Row, (∀ i : ℤ, Edge (a.atIndex i) (b.atIndex i)) ∧
      ∃ k : ℤ, a.atIndex k = x ∧ b.atIndex k = y := by
  cases h with
  | sink0 u =>
    refine ⟨whole S, multiple S 2 (by decide) (by decide), ?_, u, whole_at .., ?_⟩
    · intro i
      simpa [Row.atIndex, whole, multiple] using Edge.sink0 i
    · simp [Row.atIndex, multiple]
  | sink1 u =>
    refine ⟨whole S, ⟨S,2,1,by decide,by decide,by decide⟩, ?_, u, whole_at .., rfl⟩
    intro i
    rw [whole_at]
    exact Edge.sink1 i
  | am e u =>
    refine ⟨multiple (A e) 5 (by decide) (by decide), multiple (A e) 3 (by decide) (by decide),
      ?_, u, ?_, ?_⟩
    · intro i
      simpa [Row.atIndex, multiple] using Edge.am e i
    all_goals simp [Row.atIndex, multiple]
  | cm e u =>
    refine ⟨multiple (C e) 3 (by decide) (by decide), multiple (C e) 25 (by decide) (by decide),
      ?_, u, ?_, ?_⟩
    · intro i
      simpa [Row.atIndex, multiple] using Edge.cm e i
    all_goals simp [Row.atIndex, multiple]
  | ca e x h =>
    refine ⟨modRow (C e) x, modRow (A e) x, ?_, x / 30, modRow_at .., modRow_at ..⟩
    intro i
    exact Edge.ca e (30*i+x%30) (by omega)
  | ac e x h =>
    refine ⟨modRow (A e) x, modRow (C (!e)) x, ?_, x / 30, modRow_at .., modRow_at ..⟩
    intro i
    exact Edge.ac e (30*i+x%30) (by omega)
  | badA e x h ha =>
    refine ⟨modRow (A e) x, modRow S x, ?_, x / 30, modRow_at .., modRow_at ..⟩
    intro i
    unfold Active at ha
    exact Edge.badA e (30*i+x%30) (by omega) (by unfold Active; omega)
  | test e x h =>
    have hx := h.1
    refine ⟨modRow (A e) x, ⟨B e,30,x%30-1,by omega,by omega,by decide⟩, ?_,
      x / 30, modRow_at .., ?_⟩
    · intro i
      change Edge (A e,30*i+x%30) (B e,30*i+(x%30-1))
      rw [← add_sub_assoc]
      apply Edge.test
      unfold Active at h ⊢
      omega
    · simp only [Row.atIndex, Prod.mk.injEq, true_and]
      omega
  | bm e u =>
    refine ⟨multiple (B e) 2 (by decide) (by decide),
      multiple (B (!e)) 5 (by decide) (by decide), ?_, u, ?_, ?_⟩
    · intro i
      simpa [Row.atIndex, multiple] using Edge.bm e i
    all_goals simp [Row.atIndex, multiple]
  | oddB y h =>
    refine ⟨modRow (B true) y, modRow S y, ?_, y / 30, modRow_at .., modRow_at ..⟩
    intro i
    exact Edge.oddB (30*i+y%30) (by omega)
  | badB e y h ha =>
    refine ⟨modRow (B e) y, modRow S y, ?_, y / 30, modRow_at .., modRow_at ..⟩
    intro i
    unfold Active at ha
    exact Edge.badB e (30*i+y%30) (by omega) (by unfold Active; omega)

end Kohl.Encoding
