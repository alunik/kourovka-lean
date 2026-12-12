import K2180.RecursionLocked
import K2180.GenericRevise
import K2180.WitnessStable

/-! A child stage with an installed conjugator, closed under all future
changes of the free entries and under simultaneous enlargement. -/
namespace K2180.Recursion.Child
open Local Arena History Assembly Set
noncomputable section

variable {A : Base.Alphabet} {N : ℤ} {r : ℕ} {κ : Type}
  {G : Stage A} {P : Pair G.C N r}
  {M : Transport.Markers P} {F : Windows.Partition P.V (4*M.working)}
  {d : Witness.Code F.ι A.d} {u v k i o w : Word A.d}
  {z y : State A G.C G.α}


namespace Locked

variable (h : Locked G M F d u v k i o) {root : Tuple A.d}

theorem more [Countable κ] {B : Normal z P.subU (ℕ × κ)}
    (inv : invariant G M F d u v k w root z B) :
    ∃ H : Register, ∀ L : Cover, H.Lifted L →
      ∀ y ∈ G.states, ∀ B' : Normal y P.subU (ℕ × κ), Normal.Above B B' L →
        invariant G M F d u v k w root y B' := by
  obtain ⟨D,rfl,T,held,anchor,path⟩ := inv
  refine ⟨combine D.reserve T.reserve,?_⟩
  intro L hr y _ B' e
  obtain ⟨hd,ht⟩ := combined hr
  obtain ⟨D',eq,hD⟩ := D.over_normal e hd
  obtain ⟨T',marks⟩ := T.enlarged hD ht
  refine ⟨D',eq,T',?_,?_,?_⟩
  · exact held.lift hD.data hD.normal.input e.old.marks
  · exact lift_anchor e.old.marks marks anchor
  · exact Relation.ReflTransGen.tail path (Or.inl ⟨e.old.marks.lift⟩)

include h in
theorem step (hz : z ∈ G.states) {B : Normal z P.subU (ℕ × κ)}
    (inv : invariant G M F d u v k w root z B)
    (x : P.U.T → Line) (hx : Regular (C := P.U) x) :
    eval (B.binding.next x hx).m.s i = eval z.m.s i ∧
    eval (B.binding.next x hx).m.s o = eval z.m.s o ∧
    invariant G M F d u v k w root (B.binding.next x hx) (B.assign x hx) := by
  obtain ⟨D,rfl,T,held,anchor,path⟩ := inv
  have e := h.free_same hz D x hx
  have hs := D.B.binding.stage hz x hx
  have hw := G.reads _ hs
  let D' := D.freeAssign x hx hw e.shift e.strip
  let T' := T.freeAssign x hx hw e.shift e.undo e.strip
  let c := Witness.read M F d G.access
  have he : eval (D.B.binding.next x hx).m.s c = eval z.m.s c :=
    held.stable D.ctrl.ins D.ctrl.outs D.ctrl.good D.ctrl.reads (D.freeEntries x)
      D'.ctrl.reads e.code (fun p j => setOne_else _ _ (Option.some_ne_none j))
  have update := T.free_update x hx hw e.shift e.undo e.strip c he anchor
  refine ⟨e.incoming,e.outgoing,D',rfl,T',?_,?_,?_⟩
  · exact held.assign (D.freeEntries x) e.code
  · change eval T.initial w = eval (D.B.binding.next x hx).m.s c *
      (D.B.binding.next x hx).m.s (Base.ref A) * (eval (D.B.binding.next x hx).m.s c)⁻¹
    rw [he,update.reference]
    exact anchor
  · exact Relation.ReflTransGen.tail path (Or.inr ⟨update⟩)

include h in
theorem place [Countable κ] (hz : z ∈ G.states) (D : Control z P.subU κ G.access u v k)
    (T : D.Trace w) (tpt : D.B.Transports i o) (held : Witness.Held M F d z.m.s D.B.input D.a)
    (anchor : eval T.initial w = eval z.m.s (Witness.read M F d G.access) * z.m.s (Base.ref A) *
      (eval z.m.s (Witness.read M F d G.access))⁻¹) :
    ∃ E : Stage A, Nonempty (Placement G.tuples E.tuples (Base.ref A) w) := by
  let K : Family G P.subU (ℕ × κ) i o :=
    { P := invariant G M F d u v k w z.m.s
      initial := ⟨z,hz,D.B,tpt,D,rfl,T,held,anchor,Relation.ReflTransGen.refl⟩
      step := fun _ hy _ _ inv x hx => h.step hy inv x hx
      extend := fun _ _ _ _ inv => more inv }
  refine ⟨K.stage,⟨K.placement w (Access.repair G.access u v k)
    (Witness.read M F d G.access) z.m.s (eval T.initial w) anchor T.acted ?_⟩⟩
  intro y _ B _ hinv
  change invariant G M F d u v k w z.m.s y B at hinv
  obtain ⟨_,_,_,_,_,path⟩ := hinv
  exact path

#print axioms more
#print axioms step
#print axioms place
end Locked
end
end K2180.Recursion.Child
