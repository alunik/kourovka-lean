import K2180.RecursionControlTools
import K2180.GenericHistory
import K2180.WitnessReady

/-! Stability of the finite controller words under changes at the free sites. -/
namespace K2180.Recursion.Child
open Local Arena History Assembly Set
noncomputable section

variable {A : Base.Alphabet} {N : ℤ} {r : ℕ} {κ : Type}
  {G : Stage A} {P : Pair G.C N r}
  {M : Transport.Markers P} {F : Windows.Partition P.V (4*M.working)}
  {d : Witness.Code F.ι A.d} {u v k i o w : Word A.d}
  {z y : State A G.C G.α}

structure Locked (G : Stage A) {N : ℤ} {r : ℕ} {P : Pair G.C N r}
    (M : Transport.Markers P) (F : Windows.Partition P.V (4*M.working))
    (d : Witness.Code F.ι A.d) (u v k i o : Word A.d) : Prop where
  apart : Disjoint P.U.T P.V.T
  shift : Windows.Frozen (A := A) P.V G.access u
  undo : Windows.Frozen (A := A) P.V G.access v
  strip : Windows.Frozen (A := A) P.V G.access k
  incoming : Windows.Frozen (A := A) P.V G.access i
  outgoing : Windows.Frozen (A := A) P.V G.access o
  code : Witness.Frozen (A := A) M F d G.access

namespace Locked

structure Same {τ : Type} (d : Witness.Code τ A.d) (u v k i o : Word A.d)
    (x y : Tuple A.d) : Prop where
  shift : eval y u = eval x u
  undo : eval y v = eval x v
  strip : eval y k = eval x k
  incoming : eval y i = eval x i
  outgoing : eval y o = eval x o
  code : d.Same x y

variable (h : Locked G M F d u v k i o)

include h in
theorem unchanged (hz : z ∈ G.states) (p : P.U.T → Line) (hp : Regular (C := P.U) p) :
    Same (A := A) d u v k i o z.m.s (alter z P.subU p hp).m.s := by
  have keep (w : Word A.d) (e : Windows.Frozen (A := A) P.V G.access w) :=
    e.alter_eq z P.subU p hp P.subV h.apart (G.reads z hz)
      (G.reads _ (Arena.inside G hz P.subU p hp))
  exact ⟨keep _ h.shift,keep _ h.undo,keep _ h.strip,keep _ h.incoming,keep _ h.outgoing,
    ⟨fun j l => keep _ ((h.code.input j l).mono (F.sub j)),
      fun j l => keep _ ((h.code.output j l).mono (F.sub j)),
      fun j l => keep _ ((h.code.transfer j l).mono (F.sub j))⟩⟩


include h in
theorem assign_same (hz : z ∈ G.states) (D : Control z P.subU κ G.access u v k)
    (p : P.U.T → Term → Line) (hp : Regular (C := P.U) p) :
    Same (A := A) d u v k i o z.m.s (D.next p hp).m.s :=
  h.unchanged hz (D.program p) (D.program_regular hp)

include h in
theorem free_same (hz : z ∈ G.states) (D : Control z P.subU κ G.access u v k)
    (x : P.U.T → Line) (hx : Regular (C := P.U) x) :
    Same (A := A) d u v k i o z.m.s (D.B.binding.next x hx).m.s :=
  h.unchanged hz (D.B.binding.program x) (D.B.binding.program_regular hx)

theorem lift_anchor {L : Cover} {s t : Tuple A.d} {c : Word A.d}
    (hm : L.Marks z.m.s y.m.s) (hs : L.Marks s t)
    (anchor : eval s w = eval z.m.s c * z.m.s (Base.ref A) * (eval z.m.s c)⁻¹) :
    eval t w = eval y.m.s c * y.m.s (Base.ref A) * (eval y.m.s c)⁻¹ := by
  have hc := hm.eval_map c
  have prod := L.comp (L.comp hc (hm (Base.ref A))) (L.inverse hc)
  exact DFunLike.ext _ _ (Enlargement.agree (hs.eval_map w) prod (DFunLike.congr_fun anchor))

/-- The installed information that accompanies the visible normal state. -/
def invariant (G : Stage A) {N : ℤ} {r : ℕ} {P : Pair G.C N r}
    (M : Transport.Markers P) (F : Windows.Partition P.V (4*M.working))
    (d : Witness.Code F.ι A.d) (u v k w : Word A.d) (root : Tuple A.d)
    (z : State A G.C G.α) (B : Normal z P.subU (ℕ × κ)) : Prop :=
  ∃ D : Control z P.subU κ G.access u v k, D.B = B ∧
    ∃ T : D.Trace w, Witness.Held M F d z.m.s D.B.input D.a ∧
    (eval T.initial w = eval z.m.s (Witness.read M F d G.access) * z.m.s (Base.ref A) *
      (eval z.m.s (Witness.read M F d G.access))⁻¹) ∧
    Keeps (Base.ref A) ⟨w,Access.repair G.access u v k,Witness.read M F d G.access⟩ root z.m.s

#print axioms unchanged
#print axioms lift_anchor
end Locked
end
end K2180.Recursion.Child
