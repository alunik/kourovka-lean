import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Group.Defs

namespace K1352
structure Sig where
  Op : Type
  ar : Op → ℕ
  pos : ∀ i, 0 < ar i

inductive Tm (S : Sig) (X : Type) : Type
  | var (x : X)
  | app (i : S.Op) (t : Fin (S.ar i) → Tm S X)

abbrev Ops (S : Sig) (X : Type) := ∀ i : S.Op, (Fin (S.ar i) → X) → X

variable {S : Sig} {X Y Z : Type}

def Tm.eval (f : Ops S Y) (v : X → Y) : Tm S X → Y
  | .var x => v x
  | .app i t => f i (fun a => (t a).eval f v)

structure Theory extends Sig where
  eqs : Set (Tm toSig ℕ × Tm toSig ℕ)

structure Model (T : Theory) (X : Type) where
  op : Ops T.toSig X
  sat : ∀ p ∈ T.eqs, ∀ v : ℕ → X, p.1.eval op v = p.2.eval op v

variable {T : Theory}

def Pres (M : Model T X) (N : Model T Y) (f : X → Y) : Prop :=
  ∀ i a, f (M.op i a) = N.op i (fun k => f (a k))

def Models {I : Type} (T : I → Theory) (X : Type) := ∀ i, Model (T i) X

abbrev Endo {I : Type} {C : I → Theory} (M : ∀ i, Model (C i) X) (f : X → X) :=
  ∀ i, Pres (M i) (M i) f

def pow1 (s : X → X → X) (x : X) : ℕ → X
  | 0 => x
  | n+1 => s (pow1 s x n) x

structure Law (s : X → X → X) (d : ℕ) : Prop where
  comm : ∀ x y, s x y = s y x
  assoc : ∀ x y z, s (s x y) z = s x (s y z)
  kill : ∀ x y, s (pow1 s x d) y = y

-- Here d counts the extra copies after the first. The exponent bound is d+1.
end K1352
