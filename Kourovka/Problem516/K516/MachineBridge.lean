import K516.MachineCore
import K516.Progression

namespace K516.Counter

def init (n : ℕ) : Mem := fun i => if i = 0 then n else 0

inductive Op (Q : Type)
  | halt
  | jump (q : Q)
  | inc (i : ℕ) (q : Q)
  | dec (i : ℕ) (zero pos : Q)

def Op.step {Q : Type} (o : Op Q) (s : Mem) (y : Q × Mem) : Prop :=
  match o with
  | .halt => False
  | .jump q => y = (q,s)
  | .inc i q => y = (q,up s i)
  | .dec i a b => y = if s i = 0 then (a,s) else (b,down s i)

def step {Q : Type} (p : Q → Op Q) (x y : Q × Mem) := (p x.1).step x.2 y

def reaches {Q : Type} (p : Q → Op Q) (a z : Q) (n : ℕ) (s : Mem) :=
  Relation.ReflTransGen (step p) (a,init n) (z,s)

structure HardProgram where
  Q : Type
  finite : Finite Q
  p : Q → Op Q
  a : Q
  z : Q
  hz : p z = .halt
  clean : ∀ n s, reaches p a z n s → reaches p a z n (fun _ => 0)
  nonRE : ¬ REPred fun n => ¬ ∃ s, reaches p a z n s

end K516.Counter
