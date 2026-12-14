import Mathlib

noncomputable section
open scoped BigOperators
open Equiv
namespace K739
abbrev Pt (p : ℕ) := Option (ZMod p)

def shift {p : ℕ} [Fact p.Prime] (i : ZMod p) : Perm (Pt p) where
  toFun x := x.map (· + i)
  invFun x := x.map (· - i)
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp

def A (p : ℕ) [Fact p.Prime] : Perm (Pt p) := shift 1

def negRecip {p : ℕ} [Fact p.Prime] : Pt p → Pt p
  | none => some 0
  | some x => if x = 0 then none else some (-x⁻¹)

theorem negRecip_inv {p : ℕ} [Fact p.Prime] : Function.Involutive (@negRecip p _) := by
  intro x
  cases x with
  | none => simp [negRecip]
  | some x =>
    by_cases hx : x = 0 <;> simp [negRecip, hx]

def B (p : ℕ) [Fact p.Prime] : Perm (Pt p) :=
  ⟨negRecip, negRecip, negRecip_inv, negRecip_inv⟩

def rels (p s t : ℕ) : Set (FreeGroup Bool) :=
  let a := FreeGroup.of false
  let b := FreeGroup.of true
  {a ^ p, b ^ 2, (a * b) ^ 3, (a ^ s * b * a ^ t * b) ^ 2}

abbrev Pres (p s t : ℕ) := PresentedGroup (rels p s t)

abbrev V (X : Type) := X × X → ℚ
def push {X : Type} (g : Perm X) (v : X × X) : X × X := (g v.1, g v.2)
def act {X : Type} (g : Perm X) (y : V X) : V X := fun v => y (push g⁻¹ v)

theorem act_mul {X : Type} (g h : Perm X) (y : V X) :
    act (g * h) y = act g (act h y) := rfl
@[simp] theorem act_one {X : Type} (y : V X) : act 1 y = y := rfl
@[simp] theorem act_zero {X : Type} (g : Perm X) : act g 0 = 0 := rfl
theorem act_add {X : Type} (g : Perm X) (y z : V X) :
    act g (y + z) = act g y + act g z := rfl
theorem act_sub {X : Type} (g : Perm X) (y z : V X) :
    act g (y - z) = act g y - act g z := rfl

def Rows {X : Type} (a b : Perm X) (s t : ℕ) (y : V X) : Prop :=
  let r := a * b
  let w := a ^ s * b * a ^ t * b
  let z := act (a ^ s) y + act (a ^ s * b * a ^ t) y
  y + act b y = 0 ∧
  act a y + act r (act a y) + act (r ^ 2) (act a y) = 0 ∧
  z + act w z = 0

def Test (p : ℕ) [Fact p.Prime] (s t : ℕ) : Prop :=
  ∀ y : V (Pt p), Rows (A p) (B p) s t y → (∀ u, y (none, u) = 0) → y = 0

variable {G X : Type} [Group G]
def Cross (q : G →* Perm X) (c : G → V X) : Prop :=
  ∀ g h, c (g * h) = c g + act (q g) (c h)

def Principal (q : G →* Perm X) (c : G → V X) : Prop :=
  ∃ z : V X, ∀ g, c g = z - act (q g) z

def AllPrincipal (q : G →* Perm X) : Prop :=
  ∀ c : G → V X, Cross q c → Principal q c

open Classical in
def Detect [Fintype X] (q : G →* Perm X) : Prop :=
  ∀ f : q.range → ℚ, (∀ v w : X × X,
    (∑ h : q.range, if push h.val v = w then f h else 0) = 0) → f = 0

end K739