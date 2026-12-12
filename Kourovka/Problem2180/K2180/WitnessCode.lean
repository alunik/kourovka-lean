import K2180.Compile
import K2180.TransportGuards
import K2180.RecursionSupported
import K2180.Recursion

/-! The three fixed entries in a common storage layout. Each word acts
simultaneously on the occurrences of just one controller type. -/
noncomputable section
namespace K2180.Witness
open Set History Local Recursion

structure Code (τ : Type) (d : ℕ) where
  input : τ → Fin 3 → Word d
  output : τ → Fin 3 → Word d
  transfer : τ → Fin 3 → Word d

structure Code.Same {τ : Type} {d : ℕ} (c : Code τ d) (s t : Tuple d) : Prop where
  input : ∀ j i, eval t (c.input j i) = eval s (c.input j i)
  output : ∀ j i, eval t (c.output j i) = eval s (c.output j i)
  transfer : ∀ j i, eval t (c.transfer j i) = eval s (c.transfer j i)

def target {V : Sites} {D : ℤ} (F : Windows.Partition V D) (Y : Chart)
    (j : F.ι) (p : (F.cells j).T) := (pose p).comp Y

variable {C : Sites} {N : ℤ} {r : ℕ} {P : Pair C N r}
  (M : Transport.Markers P) (F : Windows.Partition P.V (4*M.working))
  {κ : Type} {d : ℕ} {A : Base.Alphabet}

def index (j : F.ι) (p : (F.cells j).T) : P.U.T := M.u (M.number F j p)

def terminal (I : P.U.T → Chart) (a : P.U.T → Record κ (Option (Fin 3)))
    (j : F.ι) (i : Fin 3) (p : (F.cells j).T) : Chart :=
  (I (index M F j p)).comp ((a (index M F j p)).f.t (some i))

def bare (I : P.U.T → Chart) (j : F.ι) (i : Fin 3) (p : (F.cells j).T) : Chart :=
  (I (index M F j p)).comp (spare (i.val + 1))

def read (c : Code F.ι d) (w : Word d) : Word d :=
  (M.assignment F).join (fun j i => Access.repair w (c.input j i) (c.output j i) (c.transfer j i))

structure Frozen (c : Code F.ι A.d) (w : Word A.d) : Prop where
  input : ∀ j i, Windows.Frozen (A := A) (F.cells j) w (c.input j i)
  output : ∀ j i, Windows.Frozen (A := A) (F.cells j) w (c.output j i)
  transfer : ∀ j i, Windows.Frozen (A := A) (F.cells j) w (c.transfer j i)

theorem index_injective (j : F.ι) : Function.Injective (index M F j) :=
  M.u.injective.comp (M.number F j).injective

theorem bare_sep {I : P.U.T → Chart} (hi : Separated I) (j : F.ι) (i : Fin 3) :
    Separated (bare M F I j i) := fun _ _ _ _ eq => index_injective M F j (hi eq)

#check Frozen
#check index
#check target
#check terminal
#check read
#print axioms bare_sep
end K2180.Witness
