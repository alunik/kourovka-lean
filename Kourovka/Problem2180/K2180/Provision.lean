import K2180.Routing
import K2180.WitnessReady

/-! Before the second enlargement the free coordinates and all
three auxiliary stacks are empty. Their transport words are fixed. -/
namespace K2180.Arena.Entrance
open Local Windows Recursion Recursion.Child Set
open Transport (Aligned Markers)
noncomputable section
variable {A : Base.Alphabet} {B : Stage A} {z : State A B.C B.α} {w : Word A.d}
  (D : Entrance B z w) (M : Markers D.P) (F : Partition D.P.V (4*M.working))

variable (t₀ : D.P.U.T) (Y : Chart) (h : D.Covers Y)
    (hy : Separated (position D.P.U Y)) (E : Dispatch M F D.y D.X D.O Y)

theorem starts : ∀ p x, restrict D.P.subU (D.afterV E.v E.hv).value p (D.G.root x) =
    D.exitChart x := by
  rw [D.afterV_U]
  exact fun _ _ => rfl

def build : Control (D.afterV E.v E.hv) D.P.subU (D.G.positive w t₀)
    B.access (E.u 0) (E.u 1) (E.u 2) :=
  Control.start (E.u 1) (D.cells_sep t₀ Y h) D.G.root D.exitChart Y
    (D.starts M F Y E) (B.reads _ (D.afterV_mem E.v E.hv))
    E.hi E.ho hy D.input_finite E.input E.strip

include t₀ h hy in
theorem no_correction : eval (D.afterV E.v E.hv).m.s
    (Access.repair B.access (E.u 0) (E.u 1) (E.u 2)) = 1 :=
  Control.initial (D.cells_sep t₀ Y h) D.G.root D.exitChart Y
    (D.starts M F Y E) (B.reads _ (D.afterV_mem E.v E.hv))
    E.hi E.ho hy D.input_finite E.input E.output E.strip

theorem transports : (D.build M F t₀ Y h hy E).B.Transports (E.u 3) (E.u 4) :=
  ⟨E.freeIn,E.freeOut⟩

theorem ready : let d := D.build M F t₀ Y h hy E
    Witness.Ready M F E.code (D.afterV E.v E.hv).m.s d.B.input d.B.output d.a (M.template E.sense) :=
  Witness.Ready.of_bare (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    E.hi E.ho D.input_finite D.output_finite E.inShift E.outShift E.transfer

theorem countable_calls : Countable (D.G.positive w t₀) := by
  have := B.small
  exact D.G.positive_countable w t₀

#print axioms ready
#print axioms no_correction
end
end K2180.Arena.Entrance
