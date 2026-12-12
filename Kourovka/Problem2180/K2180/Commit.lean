import K2180.Blank
import K2180.Realize
import K2180.RecursionLocked
import K2180.GenericRevise

/-! A terminal assignment changes the active entrance parameter and
the recorded trace together. This is the one step at which the
conjugating map has to be specified in full. -/
namespace K2180.Arena.Entrance
open Local Windows Recursion Recursion.Child Set
open Transport (Aligned Markers)
noncomputable section
variable {A : Base.Alphabet} {B : Stage A} {z : State A B.C B.α} {w : Word A.d}
  (D : Entrance B z w) (M : Markers D.P) (F : Partition D.P.V (4*M.working))

variable {t₀ : D.P.U.T} {Y : Chart} {E : Dispatch M F D.y D.X D.O Y}
  {L : Cover} {y : State A B.C B.α}

def Filled (d : Control y D.P.subU (D.G.positive w t₀) B.access (E.u 0) (E.u 1) (E.u 2))
    (C : Line) : Prop :=
  ∃ p : D.P.U.T → Term → Line, Regular (C := D.P.U) p ∧
    ∀ s : History.Tuple A.d, E.code.Same y.m.s s →
      Access.Reads (eval s B.access) d.B.input d.B.output (fun i => (d.terminal p i).q) →
        eval s (Witness.read M F E.code B.access) = C

theorem equipped (E : Dispatch M F D.y D.X D.O Y) :
    Locked B M F E.code (E.u 0) (E.u 1) (E.u 2) (E.u 3) (E.u 4) :=
  ⟨D.disjoint,E.short _,E.short _,E.short _,E.short _,E.short _,E.long⟩

theorem commit (hy : y ∈ B.states) (b : D.Blank M F t₀ Y E L y) {C : Line}
    (hc : C * y.m.s (Base.ref A) * C⁻¹ = eval y.m.s w)
    (fill : D.Filled M F (E := E) b.d C) :
    ∃ s ∈ B.states, ∃ d : Control s D.P.subU (D.G.positive w t₀) B.access (E.u 0) (E.u 1) (E.u 2),
      ∃ t : d.Trace w, d.B.Transports (E.u 3) (E.u 4) ∧
        Witness.Held M F E.code s.m.s d.B.input d.a ∧
        eval t.initial w = eval s.m.s (Witness.read M F E.code B.access) * s.m.s (Base.ref A) *
          (eval s.m.s (Witness.read M F E.code B.access))⁻¹ := by
  obtain ⟨p,hp,read⟩ := fill
  have keep := (D.equipped M F E).assign_same hy b.d p hp
  have hn : b.d.next p hp ∈ B.states :=
    Arena.inside B hy _ (b.d.program p) (b.d.program_regular hp)
  have hw := B.reads _ hn
  let d := b.d.assign p hp hw keep.shift keep.strip
  let t := b.t.assign p hp hw keep.shift keep.undo keep.strip
  have acted := read _ keep.code d.read
  have tr := b.d.transports b.ports p hp keep.incoming keep.outgoing
  have held := b.terminals.input.assign p keep.code
  refine ⟨_,hn,d,t,tr,held,?_⟩
  have e : t.initial = y.m.s := b.init
  have mark : (b.d.next p hp).m.s (Base.ref A) = y.m.s (Base.ref A) :=
    Function.update_of_ne (Base.different A).symm _ _
  rw [e,acted,mark,hc]

include D in
theorem before : ∃ M : Markers D.P, ∃ F : Partition D.P.V (4*M.working),
    ∃ t₀ : D.P.U.T, ∃ Y : Chart, ∃ E : Dispatch M F D.y D.X D.O Y,
    ∃ (L : Cover) (y : State A B.C B.α), y ∈ B.states ∧
      ∃ b : D.Blank M F t₀ Y E L y, ∃ C : Line,
        C * y.m.s (Base.ref A) * C⁻¹ = eval y.m.s w ∧
        ∃ a : ℤ → ℝ, ∃ G : Transport.Guarded M.t a (Witness.radius D) C, M.Repeats G := by
  obtain ⟨M⟩ := Transport.markers D.P D.k_pos
  obtain ⟨F,_⟩ := split_sites D.P.V (4*M.working) 0
  obtain ⟨p,hp⟩ := D.P.U.nonempty
  let t₀ : D.P.U.T := ⟨p,hp⟩
  obtain ⟨Y,h,hy,⟨E⟩⟩ := D.route M F
  obtain ⟨R,hR⟩ := D.keep_blank M F t₀ Y h hy E
  obtain ⟨L,hL,y,h₁,e,C,hc,g⟩ := D.realize M E.v E.hv R
  obtain ⟨b⟩ := hR L hL y e
  exact ⟨M,F,t₀,Y,E,L,y,h₁,b,C,hc,g⟩

#print axioms before
#print axioms commit
end
end K2180.Arena.Entrance
