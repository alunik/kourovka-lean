import K2179.Update
import K2179.Spacing

/-! The two selected old tiles other than at the storage address have
fixed contents. The controller can carry arbitrary regular parameters,
even when these are not finite prefix substitutions. -/
namespace K2179.Stages
open K2179.Units K2179.Letters K2179.Readout
open K2179.Insert (X OnBox parallel perm S put)
noncomputable section

abbrev Supply := {q : Parameter // Sep.FiniteState (q.val false) ∧ Sep.DensePatches (q.val false)}

def baseline (z : Parameter) (h : Insert.perm z.property ∈ Rotations.F) : Supply :=
  ⟨z,Frozen.finite_pieces (Perfect.good h).pieces⟩

def frozen (z : Supply) : Letter := Frozen.constant z.val.property z.property.1 z.property.2

@[simp] theorem frozen_eval (z : Supply) (q : Parameter) :
    applyLetter (frozen z) q = z.val := rfl

def freezes (q : Values) (hq : FinitePieces q) := fun m => frozen (baseline (q m) (hq m))

theorem freezes_eq {q : Values} (hq : FinitePieces q) {m n : ℤ} (e : q m = q n) :
    freezes q hq m = freezes q hq n := by
  apply congrArg frozen
  exact Subtype.ext e

variable {τ : Type} [Finite τ] {d : ℕ}

/-- A fixed reader that accepts any finite list of pairs of deep addresses. -/
structure Station (τ : Type) (d : ℕ) where
  I : Type
  input : I × X → ℝ
  output : I × X → ℝ
  target : τ → I × X → ℝ
  codes : Option τ → Sep.Word
  separated : Insert.Sep codes
  positive : ∀ t, 0 < (codes t).length
  script : τ → Script d
  controller : Sep.Word → Sep.Word → Supply

namespace Station

variable (T : Station τ d)

def block (F : Targets τ Supply) : Block where
  τ := τ
  finite := inferInstance
  codes := T.codes
  separated := T.separated
  positive := T.positive
  C := Supply
  targets := F
  supply := T.controller

def Ready (s : Fin d → Line) (a : Fin d) (i j : Sep.Word) : Prop :=
  ∀ t, ∃ m : Slot Line, Access s a (T.script t) m ∧
    OnBox m.inputShift.toEquiv (box (i ++ T.codes (some t)) T.input) (parallel (fun _ => S)) ∧
    OnBox m.outputShift.toEquiv (box (j ++ T.codes (some t)) T.output) (parallel (fun _ => S)) ∧
    ∀ x : T.I × X, m.move (box (j ++ T.codes (some t)) T.output
      (x.1,put [true,false] x.2)) = T.target t x

def Loaded (s : Fin d → Line) (a : Fin d) (Q : Letter) (q : T.I → Parameter) : Prop :=
  ∀ r x, s a (T.input (r,x)) = T.output (r,Q.F (q r).val false x)

def Acts (F : Targets τ Supply) (t : τ) (z : Supply) (q : T.I → Parameter) (y : Line) : Prop :=
  OnBox y.toEquiv (T.target t) (parallel (fun r => perm (F.valid t z _ (q r).property)))

theorem mount (F : Targets τ Supply) (c : Choice (T.block F)) (t : τ)
    {s : Fin d → Line} {a : Fin d} {q : T.I → Parameter} {y : Line}
    (hr : T.Ready s a c.i c.j) (hl : T.Loaded s a c.Q q)
    (hy : T.Acts F t (T.controller c.i c.j) (fun r => applyLetter c.Q (q r)) y) :
    Mounted s a (T.script t) y c t := by
  obtain ⟨m,access,inp,out,mov⟩ := hr t
  refine ⟨T.I,fun r => (q r).val,fun r => (q r).property,T.input,T.output,
    m,hl,access,inp,out,?_⟩
  unfold Acts at hy
  rw [← funext mov] at hy
  exact hy

end Station
#print axioms Station.mount
#print axioms freezes_eq
end
end K2179.Stages
