import Mathlib
noncomputable section
namespace K1618
structure Stage (Q A : Type) [Group Q] [AddCommGroup A] where
  coord : Q ≃ (ℕ →₀ A)
  drop : Q →* Q
  up : Q →* Q
  act : Q → AddAut A
  act_one : ∀ a, act 1 a = a
  act_mul : ∀ q r a, act (q*r) a = act q (act r a)
  seed : A
  coord_one : coord 1 = 0
  drop_apply : ∀ q i, coord (drop q) i = coord q (i+1)
  up_zero : ∀ q, coord (up q) 0 = 0
  up_succ : ∀ q i, coord (up q) (i+1) = coord q i
  mul_zero : ∀ a b, coord (a*b) 0 = coord a 0 + act (drop a) (coord b 0)

variable {Q A B : Type} [Group Q] [AddCommGroup A] [AddCommGroup B]
namespace Stage
variable (S : Stage Q A)
def hd (q : Q) := S.coord q 0
def base (a : A) := S.coord.symm (Finsupp.single 0 a)
def letter (i : ℕ) := S.coord.symm (Finsupp.single i S.seed)
def Generates : Prop := Subgroup.closure (Set.range S.letter) = ⊤
end Stage

structure Step (S : Stage Q A) (M : Type) [AddCommGroup M] where
  act : Q → AddAut M
  act_one : ∀ b, act 1 b = b
  act_mul : ∀ q r b, act (q*r) b = act q (act r b)
  f : M →+ A
  v : M
  fv : f v = S.seed
  equiv : ∀ q b, f (act q b) = S.act q (f b)

structure Signed (S : Stage Q A) where
  aug : A →+ ℤ
  seed : aug S.seed = 1
  aug_act : ∀ q a, aug (S.act q a) = (-1 : ℤ) ^ (aug (S.hd q)).natAbs * aug a
  base_act : ∀ a b, S.act (S.base a) b = ((-1 : ℤ) ^ (aug a).natAbs) • b

structure Deep {S : Stage Q A} (D : Signed S) (m : ℕ) where
  d : A →+ ℤ
  a : A
  da : d a = 1
  dc : d S.seed = 0
  aug_a : D.aug a = 0
  mem : S.base a ∈ Subgroup.derivedSeries Q (m-1)

structure Positive {S : Stage Q A} {m : ℕ} {D : Signed S} (U : Deep D m)
    (E : Step S B) [LinearOrder B] : Prop where
  mono : ∀ q, StrictMono (E.act q)
  nonzero : E.v ≠ 0
  neg : S.act (S.base S.seed) S.seed = -S.seed
  deform : ∀ r : ℕ, let b := ((fun x => x + E.act (S.base S.seed) x)^[r]) E.v
    E.act (S.base U.a) b = b + b + E.act (S.base S.seed) b
end K1618
