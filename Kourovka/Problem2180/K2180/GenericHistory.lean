import K2180.GenericProgram

/-! History retained by a concrete controller. Its baseline tuple is lifted
with the current state. The repair word and all protected letters are tested
only on their actual open charts. -/
noncomputable section
namespace K2180.Recursion.Child.Control

open Arena Local History Set
open Generic (Fibers)
open Generic.Fibers

variable {A : Base.Alphabet} {C U : Sites} {α κ : Type} {z y : State A C α}
  {sub : U.T ⊆ C.T} {access u v k w : Word A.d}

structure Trace (D : Control z sub κ access u v k) (w : Word A.d) where
  I : Type
  small : Countable I
  F : Fibers I A.d
  S : Set I
  site : S → U.T
  H : I → ℤ
  initial : Tuple A.d
  reference : initial (Base.ref A) = z.m.s (Base.ref A)
  acted : eval z.m.s w = eval z.m.s (Access.repair access u v k) * eval initial w *
    (eval z.m.s (Access.repair access u v k))⁻¹
  correspondence : F.Corresponds (Base.extra A) site D.B.occurrences
  target : F.Target (J := fun _ => κ) w (Base.extra A) site H (position U D.Y) (fun _ => D.f.c)
  distinct : F.Distinct w (Base.extra A) site
  binary : ∀ i, H i = 0 ∨ H i = 1
  cost : ∀ b i, mark (Base.extra A) S b i = H (F.act b i) - H i
  original : F.Along initial w (F.region w (Base.extra A) S) H (fun _ => 1)
  current : F.Along z.m.s w (F.region w (Base.extra A) S) H
    (F.alongSite w (Base.extra A) site D.B.q)
  readout : (F.restricted (F.region w (Base.extra A) S)).Follows
    (eval z.m.s (Access.repair access u v k)) 1
    (pow H (F.alongSite w (Base.extra A) site D.B.q))

namespace Trace
variable {D : Control z sub κ access u v k} {D' : Control y sub κ access u v k}
  (T : D.Trace w)

abbrev W := T.F.region w (Base.extra A) T.S
abbrev Q (q : U.T → Line) := T.F.alongSite w (Base.extra A) T.site q

def reserve : Register where
  charts := range T.F.box
  lines := range T.initial
  small := by have := T.small; exact countable_range _
  few := countable_range _

theorem enlarged {L : Cover} (h : D.Above D' L) (hr : T.reserve.Lifted L) :
    ∃ T' : D'.Trace w, L.Marks T.initial T'.initial := by
  choose box hb using fun i => hr.1 (T.F.box i) (mem_range_self i)
  choose init hi using fun i => hr.2 (T.initial i) (mem_range_self i)
  have ei : L.Marks T.initial init := hi
  have es := h.normal.old.marks
  have er : init (Base.ref A) = y.m.s (Base.ref A) := by
    have e := ei (Base.ref A)
    rw [T.reference] at e
    exact DFunLike.ext _ _ (congrFun (L.unique e (es _)))
  have act : eval y.m.s w = eval y.m.s (Access.repair access u v k) * eval init w *
      (eval y.m.s (Access.repair access u v k))⁻¹ := by
    have ek := es.eval_map (Access.repair access u v k)
    have prod := L.comp (L.comp ek (ei.eval_map w)) (L.inverse ek)
    exact DFunLike.ext _ _ (Enlargement.agree (es.eval_map w) prod (DFunLike.congr_fun T.acted))
  refine ⟨⟨T.I,T.small,T.F.enlarged box hb,T.S,T.site,T.H,init,er,act,
    T.correspondence.enlarged hb h.normal.occ_input h.normal.occ_output (fun _ => rfl),
    T.target.enlarged hb h.position_map (fun _ => h.c),T.distinct.enlarged hb,T.binary,T.cost,?_,
    T.current.enlarged_site hb es h.normal.stored L.unit T.binary,
    read_lift T.readout hb (es.eval_map _) h.normal.stored L.unit T.binary⟩,ei⟩
  rw [enlarged_region]
  exact T.original.enlarged hb hi (fun _ => L.unit) T.binary

end Trace
end K2180.Recursion.Child.Control
