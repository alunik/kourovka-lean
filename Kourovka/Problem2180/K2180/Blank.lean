import K2180.Provision
import K2180.GenericStart
import K2180.WitnessLift

/-! The second enlargement respects every prepared slot and preserves
the initial action on the protected set, even before any data is written. -/
namespace K2180.Arena.Entrance
open Local Windows Recursion Recursion.Child Set
open Transport (Aligned Markers)
noncomputable section
variable {A : Base.Alphabet} {B : Stage A} {z : State A B.C B.α} {w : Word A.d}
  (D : Entrance B z w) (M : Markers D.P) (F : Partition D.P.V (4*M.working))

variable (t₀ : D.P.U.T) (Y : Chart) (h : D.Covers Y)
    (hy : Separated (position D.P.U Y)) (E : Dispatch M F D.y D.X D.O Y)

def trace : (D.build M F t₀ Y h hy E).Trace w :=
  Control.Trace.start D t₀ Y h E.v E.hv (D.build M F t₀ Y h hy E)
    rfl rfl rfl rfl rfl (D.no_correction M F t₀ Y h hy E)

structure Blank (L : Cover) (y : State A B.C B.α) where
  d : Control y D.P.subU (D.G.positive w t₀) B.access (E.u 0) (E.u 1) (E.u 2)
  t : d.Trace w
  init : t.initial = y.m.s
  ports : d.B.Transports (E.u 3) (E.u 4)
  c : Chart
  chart : L.maps (M.template E.sense) c
  terminals : Witness.Ready M F E.code y.m.s d.B.input d.B.output d.a c

include h hy in
theorem keep_blank :
    ∃ R : Register, ∀ L : Cover, R.Lifted L →
      ∀ y : State A B.C B.α, State.Above L (D.afterV E.v E.hv) y →
        Nonempty (D.Blank M F t₀ Y E L y) := by
  have := D.countable_calls t₀
  let d := D.build M F t₀ Y h hy E
  let t := D.trace M F t₀ Y h hy E
  let g : Register := ⟨{M.template E.sense},∅,countable_singleton _,countable_empty⟩
  refine ⟨combine d.reserve (combine t.reserve g),?_⟩
  intro L hL y e
  obtain ⟨a,b⟩ := combined hL
  obtain ⟨b,hc⟩ := combined b
  obtain ⟨c,ec⟩ := hc.1 (M.template E.sense) (mem_singleton _)
  obtain ⟨d',ed⟩ := d.enlarge e a
  obtain ⟨t',et⟩ := t.enlarged ed b
  have eq : t'.initial = y.m.s := by
    funext i
    exact DFunLike.ext _ _ (congrFun (L.unique (et i) (e.marks i)))
  have hr := D.ready M F t₀ Y h hy E
  exact ⟨⟨d',t',eq,(D.transports M F t₀ Y h hy E).enlarge ed.normal,c,ec,
    hr.lift ed.data ed.normal.input ed.normal.output e.marks ec⟩⟩

#print axioms keep_blank
end
end K2180.Arena.Entrance
