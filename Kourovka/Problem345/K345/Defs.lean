import K345.Chain

namespace K345
open Matrix
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
abbrev MU (n : ℕ) := (Mat n)ˣ

variable {n : ℕ}
def Strict (X : Mat n) : Prop := ∀ i j, j ≤ i → X i j = 0
def Upper (x : MU n) : Prop := Strict (x.val - 1)
def EvenM (x : MU n) : Prop := ∀ i j, (2:ℤ) ∣ (x.val - 1) i j
def HasT (S : Subgroup (MU n)) (i j : Fin n) (a : ℤ) : Prop :=
  ∃ x ∈ S, x.val = 1 + Matrix.single i j a
def Spread (x : MU n) (L : ℕ) : Prop := ∀ a b : Fin n, a.val + L ≤ b.val →
  ∃ i j, a ≤ i ∧ i < j ∧ j ≤ b ∧ ¬(2:ℤ) ∣ x.val i j
def LeadingOdd (x : MU n) : Prop :=
  ∃ i j : Fin n, i < j ∧ ¬(2:ℤ) ∣ x.val i j ∧
    ∀ a b : Fin n, a<b → b.val+i.val<j.val+a.val → x.val a b=0
end K345
