import Mathlib

/-! Coordinates of the finite block with n prefix bits and one swap bit. -/
set_option autoImplicit false

namespace K21122

abbrev B := ZMod 2
abbrev S (n : ℕ) := Fin n → B
abbrev V (n : ℕ) := S n → B

@[ext] structure E (n : ℕ) where
  a : V n
  b : V n
  c : B
  s : S n
  bit : B

variable {n : ℕ}

def dot (a b : V n) : B := ∑ u, a u * b u
def tr (s : S n) (a : V n) : V n := fun u => a (u + s)

def op (x y : E n) : E n :=
  let a' := tr x.s (if x.bit = 0 then y.a else y.b)
  let b' := tr x.s (if x.bit = 0 then y.b else y.a)
  let c' := if x.bit = 0 then y.c else y.c + dot y.a y.b
  ⟨x.a + a', x.b + b', x.c + c' + dot x.a b', x.s + y.s, x.bit + y.bit⟩

def unitE (n : ℕ) : E n := ⟨0,0,0,0,0⟩
def centralE (n : ℕ) : E n := ⟨0,0,1,0,0⟩
def hitE (n : ℕ) : E n := ⟨fun u => if u = 0 then 1 else 0,0,0,0,1⟩

end K21122
