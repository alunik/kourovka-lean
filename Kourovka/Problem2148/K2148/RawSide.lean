import K2148.Fan

/-! Static labels of marks before an integral correction is selected. -/
namespace K2148.Correction

/-- The two ends of an internal edge have opposite signs. -/
inductive Tag (D I : Type) where
  | outEdge (e : D)
  | inEdge (e : D)
  | terminal (i : I)

variable {Q G C D I : Type}

/-- Evaluation of a mark using internal and terminal corrections. -/
def Tag.value (F : D → ℤ) (A : I → ℤ) : Tag D I → ℤ
  | .outEdge e => F e
  | .inEdge e => -F e
  | .terminal i => A i

/-- A side with signs and incidence indices, before evaluating a flow. -/
structure RawSide (Q G C D I : Type) where
  start : G
  marks : List (C × Tag D I)
  label : Q

def RawSide.eval (F : D → ℤ) (A : I → ℤ) (s : RawSide Q G C D I) : Side Q G C :=
  ⟨s.start, s.marks.map (fun v => (v.1, Tag.value F A v.2)), s.label⟩

end K2148.Correction
