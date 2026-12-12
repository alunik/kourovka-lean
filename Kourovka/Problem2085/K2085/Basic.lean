import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Fin

set_option autoImplicit false
noncomputable section
namespace K2085

abbrev Letter (α : Type) := α × Bool
abbrev Word (α : Type) := List (Letter α)
variable {α V : Type}
abbrev Phase (w : Word α) := Fin w.length

def bar (x : Letter α) : Letter α := (x.1, !x.2)
@[simp] theorem bar_bar (x : Letter α) : bar (bar x) = x := by simp [bar]

def nxt (w : Word α) : Equiv.Perm (Phase w) := finRotate w.length
def lhs (w : Word α) (i : Phase w) : Letter α := bar (w.get ((nxt w).symm i))
def rhs (w : Word α) (i : Phase w) : Letter α := w.get i
def pre (w : Word α) (i : Phase w) : FreeGroup α := FreeGroup.mk (w.take i.val)

def Primitive {G : Type} [Group G] (g : G) : Prop :=
  ∃ (β : Type) (e : G ≃* FreeGroup β) (b : β), e g = FreeGroup.of b

def Tame (g : FreeGroup α) : Prop :=
  ¬ Primitive g ∧ ∀ (H : Subgroup (FreeGroup α)) (n : ℕ), 0 < n →
    ∀ hn : g ^ n ∈ H, (∀ k : ℕ, 0 < k → k < n → g ^ k ∉ H) →
    Primitive (⟨g ^ n, hn⟩ : H) ∨ H.index = n

def RootFree (g : FreeGroup α) : Prop :=
  ∀ (a : FreeGroup α) (n : ℕ), 2 ≤ n → g ≠ a ^ n

def step (p : α → Equiv.Perm V) (x : Letter α) : Equiv.Perm V :=
  if x.2 then p x.1 else (p x.1).symm

def act (p : α → Equiv.Perm V) (v : V) (g : FreeGroup α) : V :=
  (FreeGroup.lift (fun a => (p a)⁻¹) g)⁻¹ v

@[simp] theorem act_one (p : α → Equiv.Perm V) (v : V) : act p v 1 = v := by simp [act]
theorem act_mul (p : α → Equiv.Perm V) (v : V) (g h : FreeGroup α) :
    act p v (g * h) = act p (act p v g) h := by simp [act]
@[simp] theorem act_of (p : α → Equiv.Perm V) (v : V) (a : α) :
    act p v (FreeGroup.of a) = p a v := by simp [act]
@[simp] theorem act_of_inv (p : α → Equiv.Perm V) (v : V) (a : α) :
    act p v (FreeGroup.of a)⁻¹ = (p a).symm v := by simp [act]

@[simp] theorem step_bar (p : α → Equiv.Perm V) (x : Letter α) :
    step p (bar x) = (step p x).symm := by
  rcases x with ⟨a,_|_⟩ <;> rfl

def adv (w : Word α) (p : α → Equiv.Perm V) : Equiv.Perm (V × Phase w) where
  toFun z := (step p (rhs w z.2) z.1, nxt w z.2)
  invFun z := ((step p (lhs w z.2)) z.1, (nxt w).symm z.2)
  left_inv := by
    rintro ⟨v,i⟩
    simp [lhs, rhs]
  right_inv := by
    rintro ⟨v,i⟩
    simp [lhs, rhs]

/-- Every binary coloring separating the ends of a retained edge separates another. -/
def NoBridge (w : Word α) (keep : Phase w → Prop) : Prop :=
  ∀ (c : Letter α → Bool) (i : Phase w), keep i → c (lhs w i) ≠ c (rhs w i) →
  ∃ j, keep j ∧ j ≠ i ∧ c (lhs w j) ≠ c (rhs w j)

/-- At a direction d, all retained neighbors agree whenever the other turns agree. -/
def NoCut (w : Word α) (keep : Phase w → Prop) : Prop :=
  ∀ (d : Letter α) (c : Letter α → Bool),
    (∀ i, keep i → lhs w i ≠ d → rhs w i ≠ d → c (lhs w i) = c (rhs w i)) →
    ∃ b : Bool, ∀ i, keep i →
      (lhs w i = d → c (rhs w i) = b) ∧ (rhs w i = d → c (lhs w i) = b)

def Good (w : Word α) (keep : Phase w → Prop) : Prop :=
  NoBridge w keep ∧ NoCut w keep

def Retained (w : Word α) (p : α → Equiv.Perm V) (o y : V) (i : Phase w) : Prop :=
  ∃ j : ℕ, act p o ((FreeGroup.mk w)^j * pre w i) = y

def Transit (p : α → Equiv.Perm V) (o : V) : Prop :=
  ∀ v, ∃ g, act p o g = v

def EdgeAt (w : Word α) (p : α → Equiv.Perm V) (s : V × Phase w) : α × V :=
  ((rhs w s.2).1, if (rhs w s.2).2 then s.1 else (adv w p s).1)

/-- Marked path in an arbitrarily completed permutation action. -/
structure Seed (w : Word α) (V : Type) where
  p : α → Equiv.Perm V
  mark : Phase w → V
  follows : ∀ i, step p (rhs w i) (mark i) = mark (nxt w i)
  outside : ∀ v, ∃ i, v ≠ mark i
  good : ∀ v, Good w (fun i => v ≠ mark i)
  escapes : ∀ s : V × Phase w, s.1 ≠ mark s.2 →
    ∃ n : ℕ, ∀ i, EdgeAt w p ((adv w p ^ n) s) ≠ EdgeAt w p (mark i, i)

def occ (w : Word α) (a : α) : ℕ := Set.ncard {i : Phase w | (rhs w i).1 = a}
def MinimalCuts (w : Word α) : Prop :=
  ∀ (v : Letter α) (c : Letter α → Bool), c v ≠ c (bar v) →
    occ w v.1 ≤ Set.ncard {i : Phase w | c (lhs w i) ≠ c (rhs w i)}

def StateAt (w : Word α) (p : α → Equiv.Perm V) (u : V) (i : Phase w) : V × Phase w :=
  (if (rhs w i).2 then u else p (rhs w i).1 u, i)

abbrev AtGen (w : Word α) (x : α) := {i : Phase w // (rhs w i).1 = x}

structure Window (w : Word α) (V : Type) where
  p : α → Equiv.Perm V
  live : V × Phase w → Prop
  stable : ∀ s, live (adv w p s) ↔ live s
  good : ∀ v, Good w (fun i => live (v,i))
  outside : ∀ v, ∃ i, live (v,i)
  missed : ∃ v i, ¬ live (v,i)

structure Rich (w : Word α) (V I : Type) [Fintype I] extends Window w V where
  tr : V × Phase w → Option I
  ordinary : ∀ s, live s ↔ tr s ≠ none
  onto : ∀ a : I, ∃ s, tr s = some a
  orbit : ∀ s t, live s → (tr s = tr t ↔ ∃ n : ℕ, (adv w p ^ n) s = t)
  odd : Odd (Fintype.card I)
  room : ∃ (x : α) (i : AtGen w x), ∀ (a : I) (S : Finset I), a ∉ S →
    S.card ≤ 4 * w.length + 4 → ∃ (u : V) (f : AtGen w x ↪ I), f i = a ∧
      (∀ j, f j ∉ S) ∧ ∀ j, tr (StateAt w p u j.val) = some (f j)

def Joined (w : Word α) (V : Type) (Y : Window w V) : Prop :=
  ∀ s t, Y.live s → Y.live t → ∃ n : ℕ, (adv w Y.p ^ n) s = t

end K2085
