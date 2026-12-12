import K1352.Statement

namespace K1352

/-! The binary term algebra modulo identities in all models. -/
namespace UniversalPair

variable {I X Y : Type} {T : I → Theory}

/-- Equality as a binary operation on every model. -/
def eqv (T : I → Theory) : Setoid (Tm (SumSig T) Bool) where
  r t u := ∀ (X : Type) (M : Models T X) (a b : X),
    bin t (sumOps M) a b = bin u (sumOps M) a b
  iseqv := ⟨fun _ _ _ _ _ => rfl,
    fun h _ _ _ _ => (h _ _ _ _).symm,
    fun h k _ _ _ _ => (h _ _ _ _).trans (k _ _ _ _)⟩

abbrev Carrier (T : I → Theory) := Quotient (eqv T)
def cl (t : Tm (SumSig T) Bool) : Carrier T := Quotient.mk (eqv T) t

def project (M : Models T X) (a b : X) (z : Carrier T) : X :=
  Quotient.lift (s := eqv T) (fun t => bin t (sumOps M) a b)
    (fun t u h => by
      change ∀ (Y : Type) (N : Models T Y) (x y : Y),
        bin t (sumOps N) x y = bin u (sumOps N) x y at h
      exact h X M a b) z

theorem ext (z w : Carrier T)
    (h : ∀ (X : Type) (M : Models T X) (a b : X),
      project M a b z = project M a b w) : z = w := by
  induction z using Quotient.inductionOn with
  | _ t =>
    induction w using Quotient.inductionOn with
    | _ u => exact Quotient.sound h

noncomputable def operations (T : I → Theory) (i : I) :
    Ops (T i).toSig (Carrier T) :=
  fun f v => cl (.app ⟨i,f⟩ (fun k => (v k).out))

theorem project_op (M : Models T X) (a b : X) (i : I) (f : (T i).Op)
    (v : Fin ((T i).ar f) → Carrier T) :
    project M a b (operations T i f v) =
      (M i).op f (fun k => project M a b (v k)) := by
  change (M i).op f (fun k => project M a b (cl (v k).out)) = _
  apply congrArg ((M i).op f)
  funext k
  exact congrArg (project M a b) (Quotient.out_eq (v k))

theorem project_component (M : Models T X) (a b : X) (i : I)
    (t : Tm (T i).toSig ℕ) (v : ℕ → Carrier T) :
    project M a b (t.eval (operations T i) v) =
      t.eval (M i).op (fun k => project M a b (v k)) := by
  induction t with
  | var => rfl
  | app f ts ih =>
    simp only [Tm.eval, project_op, ih]

noncomputable def pair (T : I → Theory) : Models T (Carrier T) :=
  fun i => ⟨operations T i, by
    intro p hp v
    apply ext
    intro X M a b
    rw [project_component, project_component]
    exact (M i).sat p hp _⟩

theorem project_eval (M : Models T X) (a b : X)
    (t : Tm (SumSig T) Y) (v : Y → Carrier T) :
    project M a b (t.eval (sumOps (pair T)) v) =
      t.eval (sumOps M) (fun k => project M a b (v k)) := by
  induction t with
  | var => rfl
  | app f ts ih =>
    simp only [Tm.eval]
    exact (project_op M a b f.1 f.2 _).trans (congrArg ((M f.1).op f.2) (funext ih))

end UniversalPair

open UniversalPair in
theorem universal {I : Type} (T : I → Theory) :
    ∃ (X : Type) (M : Models T X) (x y : X),
      (∀ z : X, ∃ t : Tm (SumSig T) Bool, z = bin t (sumOps M) x y) ∧
      ∀ (Y : Type) (N : Models T Y) (a b : Y),
        ∃ f : X → Y, (∀ i, Pres (M i) (N i) f) ∧ f x = a ∧ f y = b := by
  refine ⟨Carrier T, pair T, cl (.var false), cl (.var true), ?_, ?_⟩
  · intro z
    induction z using Quotient.inductionOn with
    | _ t =>
      refine ⟨t, UniversalPair.ext _ _ ?_⟩
      intro X M a b
      unfold bin
      rw [project_eval]
      change t.eval (sumOps M) _ = t.eval (sumOps M) _
      apply congrArg (fun v => t.eval (sumOps M) v)
      funext j
      cases j <;> rfl
  · intro Y N a b
    exact ⟨project N a b, fun i => project_op N a b i, rfl, rfl⟩

end K1352
