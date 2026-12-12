import K2180.Correction

/-! Persistent conjugacies under changes and equivariant enlargements.
The two operations may interleave in any order. -/

namespace K2180.History
open Set Correction
noncomputable section

variable {d : ℕ}
abbrev Tuple (d : ℕ) := Fin d → Line

def signed (s : Tuple d) (a : Fin d × Bool) : Line :=
  if a.2 then s a.1 else (s a.1)⁻¹

theorem apply_eval (s : Tuple d) (w : Word d) : eval s w = run (signed s) w := by
  simp [eval, run, FreeGroup.lift_mk, Bool.cond_eq_ite]
  rfl

theorem append (s : Tuple d) (w v : Word d) :
    eval s (w ++ v) = eval s w * eval s v := by
  simp [apply_eval, run]

/-- A collapse only needs to intertwine the marked generators in order
to transport a previous whole-word identity in the downward direction. -/
structure Collapse (s t : Tuple d) where
  π : ℝ → ℝ
  onto : Function.Surjective π
  mono : Monotone π
  letters : ∀ a x, π (t a x) = s a (π x)

/-- Lifting is stronger. It must respect equality over open sets. -/
structure Lift (s t : Tuple d) extends Collapse s t where
  germs : ∀ (w v : Word d) (U : Set ℝ), IsOpen U →
    EqOn (fun x => K2180.eval s w x) (fun x => K2180.eval s v x) U → EqOn (fun x => K2180.eval t w x) (fun x => K2180.eval t v x) (π ⁻¹' U)

variable {s t : Tuple d}

theorem Collapse.signed_map (p : Collapse s t) (a : Fin d × Bool) (x : ℝ) :
    p.π (signed t a x) = signed s a (p.π x) := by
  rcases a with ⟨a, _|_⟩
  · change p.π ((t a).symm x) = (s a).symm (p.π x)
    apply (s a).injective
    rw [← p.letters, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
  exact p.letters _ _

theorem Collapse.marked (p : Collapse s t) (i : Fin d) (h : s i ≠ 1) : t i ≠ 1 := by
  intro ht
  apply h
  ext x
  obtain ⟨y,rfl⟩ := p.onto x
  rw [← p.letters, ht]
  rfl

theorem Lift.eq (p : Lift s t) (w v : Word d) (h : eval s w = eval s v) :
    eval t w = eval t v := by
  ext x
  exact p.germs w v univ isOpen_univ (by rw [h]; exact Set.eqOn_refl _ _) (mem_univ (p.π x))

def conjugating (i : Fin d) (v : Word d) : Word d :=
  v ++ [(i, true)] ++ FreeGroup.invRev v

theorem conjugating_eval (i : Fin d) (v : Word d) (s : Tuple d) :
    eval s (conjugating i v) = eval s v * s i * (eval s v)⁻¹ := by
  rw [conjugating, append, append]
  have h : eval s [(i,true)] = s i := by simp [eval, FreeGroup.lift_mk]
  rw [h]
  have hinv : eval s (FreeGroup.invRev v) = (eval s v)⁻¹ := by
    change (FreeGroup.lift s) ((FreeGroup.mk v)⁻¹) = _
    exact map_inv _ _
  rw [hinv]

/-- Data for a single update after a conjugacy has been installed.
The tests are on the open call intervals and the base trace. -/
structure Update (s t : Tuple d) (i : Fin d) (w k c : Word d) where
  I : Type
  F : Family I ℝ
  σ : Equiv.Perm I
  oldP : I → Line
  newP : I → Line
  newQ : I → Line
  D : Fin d × Bool → Set ℝ
  fixed : ∀ a y, y ∉ D a → signed t a y = signed s a y
  traced : reads (signed s) D w ⊆ F.active
  reference : t i = s i
  background : eval t c = eval s c
  stable : ∀ y, y ∉ F.active → eval t k y = eval s k y
  base : F.Follows (eval s c * s i * (eval s c)⁻¹) σ (fun _ => 1)
  before : F.Follows (eval s k) 1 oldP
  after : F.Follows (eval t k) 1 newP
  word : F.Follows (eval t w) σ newQ
  edges : ∀ j, newQ j * newP j = newP (σ j)

variable {i : Fin d} {w k c : Word d}
def Correct (s : Tuple d) (i : Fin d) (w k c : Word d) : Prop :=
  eval s w = eval s (conjugating i (k ++ c))

theorem correct_iff :
    Correct s i w k c ↔ eval s w =
    eval s k * (eval s c * s i * (eval s c)⁻¹) * (eval s k)⁻¹ := by
  unfold Correct
  rw [conjugating_eval, append, mul_inv_rev]
  simp only [mul_assoc]

theorem Update.preserve (e : Update s t i w k c) (h : Correct s i w k c) :
    Correct t i w k c := by
  rw [correct_iff, e.reference, e.background]
  apply e.F.update e.σ e.oldP e.newP e.newQ e.base (correct_iff.mp h) e.before
    e.word e.after e.edges _ e.stable
  intro y hy
  rw [apply_eval, apply_eval]
  exact first_visit _ _ e.D e.fixed w y (mt (@e.traced y) hy)

def Operation (i : Fin d) (w k c : Word d) (s t : Tuple d) : Prop :=
  Nonempty (Lift s t) ∨ Nonempty (Update s t i w k c)

theorem persist (moves : Relation.ReflTransGen (Operation i w k c) s t)
    (start : Correct s i w k c) : Correct t i w k c := by
  induction moves with
  | refl => exact start
  | tail _ step ih =>
    cases step with
    | inl hp => exact (Classical.choice hp).eq _ _ ih
    | inr he => exact (Classical.choice he).preserve ih

end
end K2180.History
