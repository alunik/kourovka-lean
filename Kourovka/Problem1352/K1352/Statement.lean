import K1352.Base

namespace K1352

variable {I X : Type} {S : Sig} {T : I → Theory}

/-- The operation letters of a disjoint union of presentations. -/
def SumSig (T : I → Theory) : Sig where
  Op := Σ i, (T i).Op
  ar a := (T a.1).ar a.2
  pos a := (T a.1).pos a.2

/-- The summands act on a common carrier, with no extra compatibility laws. -/
def sumOps (M : Models T X) : Ops (SumSig T) X :=
  fun a v => (M a.1).op a.2 v

def bin (t : Tm S Bool) (f : Ops S X) (x y : X) : X :=
  t.eval f (fun b => if b then y else x)

theorem sum_pres (M : Models T X) (f : X → X) (hf : Endo (C := T) M f)
    {Y : Type} (t : Tm (SumSig T) Y) (v : Y → X) :
    f (t.eval (sumOps M) v) = t.eval (sumOps M) (fun k => f (v k)) := by
  induction t with
  | var => rfl
  | app a t ih =>
    simp only [Tm.eval]
    exact (hf a.1 a.2 _).trans (congrArg ((M a.1).op a.2) (funext ih))

theorem bin_pres {X : Type} {I : Type} {T : I → Theory}
    (M : Models T X) (t : Tm (SumSig T) Bool)
    (f : X → X) (hf : Endo (C := T) M f) (x y : X) :
    f (bin t (sumOps M) x y) = bin t (sumOps M) (f x) (f y) := by
  unfold bin
  rw [sum_pres M f hf]
  apply congrArg (fun v => t.eval (sumOps M) v)
  funext b
  cases b <;> rfl

/-- One uniform binary term defines an abelian group law killed by d + 1. -/
def JointLaw (T : I → Theory) (d : ℕ) : Prop :=
  ∃ t : Tm (SumSig T) Bool, ∀ (X : Type) (M : Models T X), Law (bin t (sumOps M)) d

def Extraction : Prop :=
  ∀ {I : Type} (T : I → Theory) (d : ℕ), 0 < d →
    (∀ i, ∃ X : Type, Nontrivial X ∧ Finite X ∧ Nonempty (Model (T i) X)) →
    JointLaw T d → ∃ i j : I, JointLaw (fun k : {k // k = i ∨ k = j} => T k.val) d

def Noncollapse : Prop :=
  ∀ {I : Type} (T : I → Theory),
    (∀ i, ∃ X : Type, Nontrivial X ∧ Nonempty (Model (T i) X)) →
    ¬ JointLaw T 0

end K1352
