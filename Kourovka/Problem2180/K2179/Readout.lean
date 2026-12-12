import K2179.LocalStep
import K2179.Assembly

/-! Read the computed power factors on the actual real line. A chart
need not be injective, so both names of a dyadic point are allowed.
Only the indicated cylinder of the variable generator is inspected. -/
namespace K2179.Readout
open K2179.Insert (X Pair Valid OnBox parallel S stack put perm)
noncomputable section

variable {ι : Type} {d : ℕ}

theorem onBox_unique {f g : Line} {i : ι → ℝ} {h : Equiv.Perm ι}
    (hf : OnBox f.toEquiv i h) (hg : OnBox g.toEquiv i h) : f = g := by
  apply DFunLike.ext
  intro x
  by_cases hx : ∃ y, x = i y
  · obtain ⟨y,rfl⟩ := hx
    exact (hf.1 y).trans (hg.1 y).symm
  · exact (hf.2 x hx).trans (hg.2 x hx).symm

/-- A single operation for a whole layer of disjoint boxes, with the
transport prescribed only on the first stack entry. -/
structure Operation (A : Line) (moves : Slot Line) (y : Line)
    (i j : ι × X → ℝ) (h : ι → Pair) : Prop where
  valid : ∀ t, Valid (h t)
  input : OnBox moves.inputShift.toEquiv i (parallel (fun _ => S))
  output : OnBox moves.outputShift.toEquiv j (parallel (fun _ => S))
  target : OnBox y.toEquiv (fun x : ι × X => moves.move (j (x.1,put [true,false] x.2)))
    (parallel (fun t => perm (valid t)))
  contents : ∀ t x, A (i (t,x)) = j (t,stack (h t) false x)

theorem Operation.read {A y : Line} {moves : Slot Line} {i j : ι × X → ℝ} {h : ι → Pair}
    (o : Operation A moves y i j h) :
    readSlot A moves.inputShift moves.outputShift moves.move = y := by
  have r := Insert.extract_many o.valid i j A.toEquiv moves.inputShift.toEquiv
    moves.outputShift.toEquiv o.contents o.input o.output
  exact onBox_unique (r.conjugate moves.move.toEquiv) o.target

def Supplied (s : Fin d → Line) (a : Fin d) (p : Slot (Word d)) (y : Line) : Prop :=
  ∃ (J : Type) (i j : J × X → ℝ) (h : J → Pair),
    Operation (s a) (p.map (eval s)) y i j h

theorem Supplied.read {s : Fin d → Line} {a : Fin d} {p : Slot (Word d)} {y : Line}
    (o : Supplied s a p y) : eval s (compile a p) = y := by
  obtain ⟨J,i,j,h,hop⟩ := o
  rw [eval_compile]
  exact hop.read

/-- The controller tile supplies the three coordinate changes at the
storage tile. These data use only static words and a prescribed shift. -/
structure Access (s : Fin d → Line) (a : Fin d) (p : Script d)
    (moves : Slot Line) : Prop where
  input : Supplied s a p.inputShift moves.inputShift
  output : Supplied s a p.outputShift moves.outputShift
  transport : Supplied s a p.move moves.move

theorem Access.read {s : Fin d → Line} {a : Fin d} {p : Script d} {moves : Slot Line}
    (o : Access s a p moves) :
    eval s (doubleRead a p) =
      readSlot (s a) moves.inputShift moves.outputShift moves.move := by
  unfold doubleRead
  rw [eval_compile]
  simp only [Slot.map, o.input.read, o.output.read, o.transport.read]

#print axioms Operation.read
#print axioms Access.read
end
end K2179.Readout
