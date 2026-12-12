import Mathlib

noncomputable section
open scoped Classical Pointwise
namespace K1012
abbrev Bit := ZMod 2
abbrev X := ℕ × Bit
abbrev Perm := Equiv.Perm X
abbrev Dig (s : ℕ → ℕ) (i : ℕ) := ZMod (s i + 2)

structure Tower where
  s : ℕ → ℕ
  om : ∀ i : ℕ, ℤ → ℤ → Dig s (i+1)
  hit : ∀ (i x y : ℕ), ∃ j ≥ i, om j x y = 0
  reset : ∀ i : ℕ, ∃ j ≥ i, s j = 0
  good : ∀ i : ℕ, om i 1 (-1) = 1
  pack : ∀ i : ℕ, (Dig s i × X) ≃ X
  home : ∀ (i : ℕ) (e : Bit), pack i (0, (0, e)) = (0, e)
  R : ∀ i : ℕ, Dig s i → Perm
  D : ℕ → ℤ → ℤ → Bit → Perm
  rzero : ∀ i, R i 0 = 1
  radd : ∀ i a b, R i (a+b) = R i a * R i b
  dzero : ∀ i, D i 0 0 0 = 1
  dadd : ∀ i x y e x' y' e',
    D i (x+x') (y+y') (e+e') = D i x y e * D i x' y' e'
  ract : ∀ i a j z, R i a (pack i (j,z)) = pack i (j+a,z)
  dact : ∀ i x y e j z, D i x y e (pack i (j,z)) = pack i (j,
     if j = 0 then D (i+1) x y e z else
     if j = 1 then R (i+1) (om i x y) z else z)
  lamp : ∀ (z : X), D 0 0 0 1 z = if z.1 = 0 then (0, z.2 + 1) else z

def alphabet (A : Tower) : Finset Perm :=
  {1, A.R 0 1, A.D 0 1 0 0, A.D 0 0 1 0, A.D 0 0 0 1}

abbrev Price := ℕ → ℕ → ℕ
def SubPrice (p : Price) : Prop :=
  ∀ x y u v, p (x+u) (y+v) ≤ p x y + p u v
def Step (A : Tower) (i : ℕ) (p p' : Price) : Prop :=
  ∀ x y : ℕ, p' x y + (if A.om i x y = 0 then 0 else 1) ≤ p x y + 1

inductive Tok (A : Tower) (i : ℕ) where
  | rot (a : Dig A.s i)
  | dir (x y : ℕ) (e : Bit)

abbrev Word (A : Tower) (i : ℕ) := List (Tok A i)

variable {A : Tower} {i : ℕ}
def letter : Tok A i → Perm
  | .rot a => A.R i a
  | .dir x y e => A.D i x y e

def price (p : Price) : Tok A i → ℕ
  | .rot _ => 1
  | .dir x y _ => p x y

def eval (w : Word A i) : Perm := (w.map letter).prod
def cost (p : Price) (w : Word A i) : ℕ := (w.map (price p)).sum

def Compress (A : Tower) (i : ℕ) (p : Price) (k : ℕ) : Prop :=
  ∃ (C : ℕ) (code : Word A i → List Bool),
    (∀ w, k * (code w).length ≤ 2 * cost p w + C) ∧
    ∀ w v a b, code w ++ a = code v ++ b → eval w = eval v ∧ a = b

def Decomp (A : Tower) (i : ℕ) (p p' : Price) : Prop :=
  ∃ (root : Word A i → Dig A.s i) (child : Word A i → Dig A.s i → Word A (i+1)),
    (∀ w, ∑ j, cost p' (child w j) ≤ cost p w + 1) ∧
    ∀ w v, root w = root v → (∀ j, eval (child w j) = eval (child v j)) → eval w = eval v

end K1012
