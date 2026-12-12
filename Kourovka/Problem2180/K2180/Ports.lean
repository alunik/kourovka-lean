import K2180.RecursionInsert
import K2180.History

/-! The occurrence invariant of the positive-copy version of the proof.
Every parameter has its own interval coordinate. The modification changes
only the open copies in a letter, including for infinitely nested storage. -/
namespace K2180.Ports
open Recursion Set
noncomputable section

variable {α β T : Type}

structure Copies (α T : Type) where
  input : α → Chart
  output : α → Chart
  place : α → T
  ins : Separated input
  outs : Separated output

variable (B : Copies α T)
def Carries (a : Line) (p : T → Line) : Prop :=
  ∀ j x, a (B.input j x) = B.output j (p (B.place j) x)

def modify (a : Line) (p p' : T → Line) : Line :=
  paste B.outs (fun j => p' (B.place j) * (p (B.place j))⁻¹) * a

variable {B} {a : Line} {p : T → Line}

theorem Carries.hit (h : Carries B a p) (x : ℝ) :
    Hit B.output (a x) ↔ Hit B.input x := by
  constructor
  · rintro ⟨j,y,e⟩
    obtain ⟨z,rfl⟩ := (p (B.place j)).surjective y
    rw [← h j] at e
    exact ⟨j,z,a.injective e⟩
  · rintro ⟨j,z,rfl⟩
    exact ⟨j,_, (h _ _).symm⟩

theorem Carries.changed (h : Carries B a p) (p' : T → Line) :
    Carries B (modify B a p p') p' := by
  intro j x
  unfold modify
  rw [show ∀ (f g : K2180.Line) x, (f * g) x = f (g x) from fun _ _ _ => rfl,h j x,paste_on]
  simp

theorem Carries.off (h : Carries B a p) (p' : T → Line) {x : ℝ}
    (hx : ¬ Hit B.input x) : modify B a p p' x = a x := by
  unfold modify
  rw [show ∀ (f g : K2180.Line) x, (f * g) x = f (g x) from fun _ _ _ => rfl]
  exact paste_off B.outs _ (mt (h.hit x).mp hx)

theorem Carries.undo (h : Carries B a p) (p' p'' : T → Line) :
    modify B (modify B a p p') p' p'' = modify B a p p'' := by
  ext x
  by_cases hx : Hit B.input x
  · obtain ⟨j,y,rfl⟩ := hx
    rw [(h.changed p').changed p'', h.changed p'']
  · rw [(h.changed p').off p'' hx, h.off p' hx, h.off p'' hx]

theorem Carries.inv (h : Carries B a p) (j : α) (x : ℝ) :
    a⁻¹ (B.output j x) = B.input j ((p (B.place j))⁻¹ x) := by
  apply a.injective
  rw [h j]
  simp

theorem Carries.inv_off (h : Carries B a p) (p' : T → Line) {x : ℝ}
    (hx : ¬ Hit B.output x) : (modify B a p p')⁻¹ x = a⁻¹ x := by
  have hh : ¬ Hit B.input (a⁻¹ x) := by
    rw [← h.hit]
    simpa
  apply (modify B a p p').injective
  rw [h.off p' hh]
  simp

/-- One family of disjoint charts in each old parameter. Their composite
list is indexed by old occurrences times inner occurrences. -/
def descend {U : Type} (B : Copies α T) (L : T → Copies β U) : Copies (α × β) U where
  input z := (B.input z.1).comp ((L (B.place z.1)).input z.2)
  output z := (B.output z.1).comp ((L (B.place z.1)).output z.2)
  place z := (L (B.place z.1)).place z.2
  ins := by
    rintro ⟨i,j⟩ ⟨k,l⟩ x y e
    simp only [Chart.comp_apply] at e
    obtain rfl := B.ins e
    exact Prod.ext rfl ((L _).ins ((B.input _).inj e))
  outs := by
    rintro ⟨i,j⟩ ⟨k,l⟩ x y e
    simp only [Chart.comp_apply] at e
    obtain rfl := B.outs e
    exact Prod.ext rfl ((L _).outs ((B.output _).inj e))

variable {U : Type} {L : T → Copies β U} {r : U → Line}

theorem Carries.desc (h : Carries B a p) (hl : ∀ i, Carries (L i) (p i) r) :
    Carries (descend B L) a r := by
  rintro ⟨i,j⟩ x
  simp only [descend, Chart.comp_apply, h i, hl _ j]

theorem Carries.descend_modify (h : Carries B a p) (hl : ∀ i, Carries (L i) (p i) r)
    (r' : U → Line) :
    modify (descend B L) a r r' = modify B a p (fun i => modify (L i) (p i) r r') := by
  ext x
  by_cases hx : Hit (descend B L).input x
  · obtain ⟨⟨i,j⟩,y,rfl⟩ := hx
    rw [(h.desc hl).changed r']
    simp only [descend, Chart.comp_apply]
    rw [h.changed _ i, (hl _).changed _ j]
  rw [(h.desc hl).off r' hx]
  by_cases he : Hit B.input x
  · obtain ⟨i,y,rfl⟩ := he
    have hn : ¬ Hit (L (B.place i)).input y := by
      rintro ⟨j,z,rfl⟩
      exact hx ⟨(i,j),z,rfl⟩
    rw [h i, h.changed, (hl _).off r' hn]
  exact (h.off _ he).symm

/-- In particular all finite descendants of a stored terminal are a
genuine family of disjoint occurrences. -/
def descendants {e : α → Chart} {t : β → Chart} (s : Setup e t) :
    Copies (List α × β) β :=
  ⟨slot e t, slot e t, Prod.snd, s.sep, s.sep⟩

theorem stored {e : α → Chart} {t : β → Chart} (s : Setup e t)
    {v : β → Line} {q : Line} (h : Solution e t v q) :
    Carries (descendants s) q v := fun z x => h.at_slot z.1 z.2 x

theorem rewrite_storage {e : α → Chart} {t : β → Chart} (s : Setup e t)
    (v v' : β → Line) (q : Line) :
    modify (descendants s) q v v' = change s v v' q := rfl

end
end K2180.Ports
