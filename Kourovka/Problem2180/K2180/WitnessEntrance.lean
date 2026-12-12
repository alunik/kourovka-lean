import K2180.WitnessGuards
import K2180.Entrance

/-! Both marked words have admissible cuts for every specialized controller. -/
noncomputable section
namespace K2180.Witness
open Set History Local Arena
open Inflation (Guards)

variable {A : Base.Alphabet} {B : Stage A} {z : State A B.C B.α} {w : Word A.d}
  (D : Entrance B z w) (M : Transport.Markers D.P) {v : D.P.V.T → Line}
  {L : Cover} {f g : Line}

def radius : ℝ := (D.P.k : ℝ) / 2

theorem pos : 0 < radius D := by
  unfold radius
  linarith [Generic.scale D.P D.large,D.hR,D.hH]

theorem wide (i : ℤ) : 4 * radius D < M.t (i+1) - M.t i := by
  have a := pos D
  unfold radius at *
  linarith [M.spacing i]

theorem both (hv : Regular (C := D.P.V) v)
    (hf : Guards L ((alter D.y D.P.subV v hv).m.s (Base.ref A)) f)
    (hg : Guards L (eval (alter D.y D.P.subV v hv).m.s w) g) :
    Sides M.t (radius D) f ∧ Sides M.t (radius D) g := by
  have room : D.H + 10 ≤ radius D := by
    unfold radius
    linarith [Generic.scale D.P D.large,D.hR,D.hH]
  have far : radius D + 5 ≤ (D.P.k : ℝ) := by
    unfold radius
    linarith [Generic.scale D.P D.large,D.hR,D.hH]
  have h : Guards L (eval (alter D.y D.P.subV v hv).m.s [(Base.ref A,true)]) f := by
    rw [apply_eval]
    exact hf
  exact ⟨near M D.hH room far D.witnessRef D.above.marks hv h,
    near M D.hH room far D.witness D.above.marks hv hg⟩

#print axioms both
end K2180.Witness
