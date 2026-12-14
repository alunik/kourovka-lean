import K1341.TreeDefs
import Mathlib.Computability.Halting

/-! First-order group formulas with de Bruijn indices and natural powers
as an abbreviation for iterated multiplication. We use universal closure
of the free variables. -/

namespace K1341

inductive Tm where
  | var (i : ℕ)
  | one
  | mul (t u : Tm)
  | inv (t : Tm)
  | pow (t : Tm) (k : ℕ)

inductive Fm where
  | eq (t u : Tm)
  | neg (p : Fm)
  | conj (p q : Fm)
  | imp (p q : Fm)
  | all (p : Fm)
  | ex (p : Fm)

variable {G : Type} [Group G]

def Tm.val (v : ℕ → G) : Tm → G
  | .var i => v i
  | .one => 1
  | .mul x y => x.val v * y.val v
  | .inv x => (x.val v)⁻¹
  | .pow x n => (x.val v) ^ n

def push (x : G) (v : ℕ → G) : ℕ → G
  | 0 => x
  | n+1 => v n

def Fm.sat : Fm → (ℕ → G) → Prop
  | .eq x y, v => x.val v = y.val v
  | .neg p, v => ¬p.sat v
  | .conj p q, v => p.sat v ∧ q.sat v
  | .imp p q, v => p.sat v → q.sat v
  | .all p, v => ∀ x : G, p.sat (push x v)
  | .ex p, v => ∃ x : G, p.sat (push x v)

def Tm.code : Tm → ℕ
  | .var i => Nat.pair 0 i
  | .one => Nat.pair 1 0
  | .mul x y => Nat.pair 2 (Nat.pair x.code y.code)
  | .inv x => Nat.pair 3 x.code
  | .pow x n => Nat.pair 4 (Nat.pair x.code n)

def Fm.code : Fm → ℕ
  | .eq x y => Nat.pair 0 (Nat.pair x.code y.code)
  | .neg p => Nat.pair 1 p.code
  | .conj p q => Nat.pair 2 (Nat.pair p.code q.code)
  | .imp p q => Nat.pair 3 (Nat.pair p.code q.code)
  | .all p => Nat.pair 4 p.code
  | .ex p => Nat.pair 5 p.code

def Common (p : Fm) : Prop :=
  ∀ (G : Type) [Group G], TreeFree G → ∀ v : ℕ → G, p.sat v

/-- The decider is only required to be correct on genuine formula codes. -/
def DecidableTheory : Prop :=
  ∃ d : ℕ → Prop, ComputablePred d ∧ ∀ p : Fm, d p.code ↔ Common p

end K1341
