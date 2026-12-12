import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Kohl

def IsCT (g : Equiv.Perm ℤ) : Prop :=
  ∃ m n r s : ℤ, 0 ≤ r ∧ r < m ∧ 0 ≤ s ∧ s < n ∧
    (∀ i j : ℤ, m * i + r ≠ n * j + s) ∧
    (∀ i : ℤ, g (m * i + r) = n * i + s) ∧
    (∀ i : ℤ, g (n * i + s) = m * i + r) ∧
    (∀ x : ℤ, (∀ i : ℤ, x ≠ m * i + r) → (∀ j : ℤ, x ≠ n * j + s) → g x = x)

def Related (s : Set (Equiv.Perm ℤ)) (x y : ℤ) : Prop :=
  ∃ g ∈ Subgroup.closure s, g x = y

inductive Tag where
  | S
  | A (e : Bool)
  | C (e : Bool)
  | B (e : Bool)
  deriving DecidableEq, Fintype
open Tag
abbrev Node := Tag × ℤ

def Active (x : ℤ) : Prop := ¬ 2 ∣ x ∧ 5 ∣ x ∧ ¬ 3 ∣ x

inductive Edge : Node → Node → Prop where
  | sink0 (u : ℤ) : Edge (S,u) (S,2*u)
  | sink1 (u : ℤ) : Edge (S,u) (S,2*u+1)
  | am (e : Bool) (u : ℤ) : Edge (A e,5*u) (A e,3*u)
  | cm (e : Bool) (u : ℤ) : Edge (C e,3*u) (C e,25*u)
  | ca (e : Bool) (x : ℤ) (h : ¬ 3 ∣ x) : Edge (C e,x) (A e,x)
  | ac (e : Bool) (x : ℤ) (h : ¬ 5 ∣ x) : Edge (A e,x) (C (!e),x)
  | badA (e : Bool) (x : ℤ) (h : ¬ 3 ∣ x) (ha : ¬ Active x) : Edge (A e,x) (S,x)
  | test (e : Bool) (x : ℤ) (h : Active x) : Edge (A e,x) (B e,x-1)
  | bm (e : Bool) (u : ℤ) : Edge (B e,2*u) (B (!e),5*u)
  | oddB (y : ℤ) (h : ¬ 2 ∣ y) : Edge (B true,y) (S,y)
  | badB (e : Bool) (y : ℤ) (h : ¬ 5 ∣ y) (ha : ¬ Active (y+1)) :
      Edge (B e,y) (S,y)

abbrev Conn := Relation.EqvGen Edge

end Kohl
