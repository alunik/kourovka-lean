import Mathlib

namespace Cut
abbrev K := ZMod 3
abbrev E := Fin 3 → K
def S (v : E) : K := v 0 + v 1 + v 2
def vec (a b c : K) : E := ![a,b,c]
def diag (a : K) : E := fun _ => a
def R (v : E) : E := vec (v 2) (v 0) (v 1)
def dot (v w : E) : K := S (v*w)
def carry (a b : K) : K := -(a*b)*(a+b)
theorem S_add (v w : E) : S (v+w) = S v + S w := by
  simp [S]; ring
theorem S_R (v : E) : S (R v) = S v := by
  simp [S,R,vec]; ring
theorem S_diag (a : K) : S (diag a) = 0 := by
  change a+a+a=0
  revert a; decide
@[ext] structure N where
  a : K
  d : K
  b : E
  t : E
  x : E
  m : E
  z : E
  ht : S t = 0

def mulN (v w : N) : N :=
  ⟨v.a+w.a, v.d+w.d+carry v.a w.a+v.a*S w.b+dot v.x w.m,
   v.b+w.b, v.t+w.t, v.x+w.x, v.m+w.m,
   v.z+w.z+(diag v.a+v.t)*w.m+v.x*w.b, by rw [S_add,v.ht,w.ht,add_zero]⟩
instance : Mul N := ⟨mulN⟩
def oneN : N := ⟨0,0,0,0,0,0,0,by simp [S]⟩
instance : One N := ⟨oneN⟩
def rho (v : N) : N :=
  ⟨v.a,v.d+v.a+v.t 0,R v.b,R v.t,R v.x,R v.m,R v.z, by rw [S_R,v.ht]⟩

inductive Sign where
  | o | i | j | k
  deriving DecidableEq
inductive Rot where
  | o | p | q
  deriving DecidableEq
def eps : Sign → E
  | .o => 1
  | .i => vec 1 (-1) (-1)
  | .j => vec (-1) 1 (-1)
  | .k => vec (-1) (-1) 1
def sign (s : Sign) (v : N) : N :=
  ⟨v.a,v.d,v.b,v.t,eps s*v.x,eps s*v.m,eps s*v.z,v.ht⟩
def rot : Rot → N → N
  | .o => id
  | .p => rho
  | .q => rho ∘ rho
def act (s : Sign) (r : Rot) (n : N) := sign s (rot r n)
def smulS : Sign → Sign → Sign
  | .o, s => s
  | s, .o => s
  | .i, .j | .j, .i => .k
  | .j, .k | .k, .j => .i
  | .k, .i | .i, .k => .j
  | _, _ => .o
def rmulR : Rot → Rot → Rot
  | .o, r => r
  | r, .o => r
  | .p, .p => .q
  | .q, .q => .p
  | _, _ => .o
def cyc : Sign → Sign
  | .o => .o
  | .i => .j
  | .j => .k
  | .k => .i
def twist : Rot → Sign → Sign
  | .o => id
  | .p => cyc
  | .q => cyc ∘ cyc
@[ext] structure G where
  n : N
  s : Sign
  r : Rot
def mulG (v w : G) : G :=
  ⟨v.n * act v.s v.r w.n, smulS v.s (twist v.r w.s), rmulR v.r w.r⟩
instance : Mul G := ⟨mulG⟩
instance : One G := ⟨⟨1,.o,.o⟩⟩
def inc (n : N) : G := ⟨n,.o,.o⟩
def liftR (n : N) : G := ⟨n,.o,.p⟩
def fourth {T : Type} [Mul T] (n : T) := n*n*n*n
instance : Fintype Sign := ⟨{.o,.i,.j,.k}, by intro s; cases s <;> simp⟩
instance : Fintype Rot := ⟨{.o,.p,.q}, by intro r; cases r <;> simp⟩
end Cut
