import K2180.InflationLocal
import K2180.GenericSetup
import K2180.WitnessEntrance
import K2180.TransportRegular

/-! The universal enlargement is chosen after specializing the controller.
All registered arrows lift at the same time as the marked words. -/
noncomputable section
namespace K2180.Arena.Entrance
open Set History Local
open Transport (Markers GuardBand Guarded)
open Inflation (Display RegularBand)

variable {A : Base.Alphabet} {B : Stage A} {z : State A B.C B.α} {w : Word A.d}
  (D : Entrance B z w) (M : Markers D.P)
  (v : D.P.V.T → Line) (hv : Regular (C := D.P.V) v) (R : Register)

/-- Register the reference letter and the whole evaluated word together
with the countable reserve supplied by the old stage. Uniqueness of lifts
identifies their displays with those of the actual tuple above it. -/
theorem realize_bands :
    ∃ L : Cover, R.Lifted L ∧ ∃ y ∈ B.states, State.Above L (D.afterV v hv) y ∧
      ∃ C : Line, C * y.m.s (Base.ref A) * C⁻¹ = eval y.m.s w ∧
        ∃ a b : ℤ → ℝ, GuardBand M.t (Witness.radius D) a ∧
          GuardBand M.t (Witness.radius D) b ∧ RegularBand M a ∧ RegularBand M b ∧
          (∀ i, C (a i) = b i) ∧ Law C := by
  obtain ⟨Q,hQ⟩ := B.lifts (D.afterV v hv) (D.afterV_mem v hv)
  let s := (D.afterV v hv).m.s
  let T : Register := {
    charts := R.charts ∪ Q.charts
    lines := insert (s (Base.ref A)) (insert (eval s w) (R.lines ∪ Q.lines))
    small := R.small.union Q.small
    few := ((R.few.union Q.few).insert _).insert _ }
  obtain ⟨L,hL,rich⟩ := Inflation.enrich T
  have keep : R.Lifted L := ⟨fun c hc => hL.1 c (Or.inl hc),
    fun f hf => hL.2 f (Or.inr (Or.inr (Or.inl hf)))⟩
  obtain ⟨y,hy,ey⟩ := hQ L ⟨fun c hc => hL.1 c (Or.inr hc),
    fun f hf => hL.2 f (Or.inr (Or.inr (Or.inr hf)))⟩
  obtain ⟨f,mf,df,gf⟩ := rich (s (Base.ref A)) (Or.inl rfl)
  obtain ⟨g,mg,dg,gg⟩ := rich (eval s w) (Or.inr (Or.inl rfl))
  have ef : f = y.m.s (Base.ref A) := DFunLike.ext _ _
    (congrFun (L.unique mf (ey.marks (Base.ref A))))
  have eg : g = eval y.m.s w := DFunLike.ext _ _
    (congrFun (L.unique mg (ey.marks.eval_map w)))
  subst f; subst g
  obtain ⟨a,b⟩ := Witness.both D M hv gf gg
  obtain ⟨u,t,C,gu,gt,ru,rt,he,hc,law⟩ :=
    Inflation.match_markers (M := M) (R := Witness.radius D)
      (Classical.choice df) (Classical.choice dg)
      (y.m.rules (Base.ref A)) (eval_rule y.m.rules w) a b (Witness.pos D) (Witness.wide D M)
  exact ⟨L,keep,y,hy,ey,C,hc,u,t,gu,gt,ru,rt,he,law⟩

#print axioms realize_bands

/-- The three slots can be selected by one common finite window after the
controller assignment and the universal enlargement. -/
theorem realize :
    ∃ L : Cover, R.Lifted L ∧ ∃ y ∈ B.states, State.Above L (D.afterV v hv) y ∧
      ∃ C : Line, C * y.m.s (Base.ref A) * C⁻¹ = eval y.m.s w ∧
        ∃ a : ℤ → ℝ, ∃ G : Guarded M.t a (Witness.radius D) C, M.Repeats G := by
  obtain ⟨L,hL,y,hy,ey,C,hC,a,b,ha,hb,ra,_,hc,law⟩ := D.realize_bands M v hv R
  exact ⟨L,hL,y,hy,ey,C,hC,a,M.regular ha hb ra law hc (Witness.wide D M) (Witness.pos D)⟩

#print axioms realize
end K2180.Arena.Entrance
