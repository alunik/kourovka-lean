import Mathlib

namespace K814
/-! Polynomial functions represented by their generation from constants and a family of variables. -/

inductive Pol {X J : Type} (v : J → X → ℚ) : (X → ℚ) → Prop
| const (c : ℚ) : Pol v (fun _ => c)
| var (j : J) : Pol v (v j)
| add {f g} : Pol v f → Pol v g → Pol v (fun x => f x + g x)
| mul {f g} : Pol v f → Pol v g → Pol v (fun x => f x * g x)

abbrev Vec := ℕ → ℚ
abbrev IVec := ℕ → ℤ

def coords (i : ℕ) (j : {j : ℕ // i < j}) (x : Vec) : ℚ := x j.val

def Tri (f : Vec → Vec) (n : ℕ) : Prop :=
  (∀ i, Pol (coords i) (fun x => f x i - x i)) ∧ ∀ i, n < i → ∀ x, f x i = x i

def up (x : IVec) : Vec := fun i => x i

theorem Pol.subst {X J Y I : Type} {v : J → X → ℚ} {w : I → Y → ℚ}
    {f : X → ℚ} (h : Pol v f) (g : Y → X)
    (hg : ∀ j, Pol w (fun y => v j (g y))) : Pol w (fun y => f (g y)) := by
  induction h with
  | const c => exact .const _
  | var j => exact hg j
  | add _ _ hf hg => exact .add hf hg
  | mul _ _ hf hg => exact .mul hf hg

theorem Pol.neg {X J : Type} {v : J → X → ℚ} {f : X → ℚ} (h : Pol v f) :
    Pol v (fun x => - f x) := by simpa using (Pol.const (v := v) (-1)).mul h
theorem Pol.sub {X J : Type} {v : J → X → ℚ} {f g : X → ℚ}
    (h : Pol v f) (k : Pol v g) : Pol v (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using h.add k.neg
end K814
