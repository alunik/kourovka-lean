import K2180.Ports

/-! Actual order automorphisms obtained by changing disjoint open fibers.
The integer labels count uses of a distinguished arrow in forward coordinates. -/

noncomputable section
namespace K2180.Generic
open Set History Correction

variable {I T : Type} {d : ℕ}

structure Fibers (I : Type) (d : ℕ) where
  box : I → Recursion.Chart
  sep : Recursion.Separated box
  act : Fin d → Equiv.Perm I

namespace Fibers

variable (L : Fibers I d)

def family : Family I ℝ where
  chart i := L.box i
  inj i := (L.box i).inj
  disj := Recursion.Separated.iff_disjoint.mp L.sep
  open_box i := (L.box i).open_range

def Coherent (s : Tuple d) : Prop :=
  ∀ a i u, s a (L.box i u) = L.box (L.act a i) u

def twist (s : Tuple d) (p : Fin d → I → Line) : Tuple d :=
  fun a => s a * Recursion.paste L.sep (p a)

abbrev Letter (d : ℕ) := Fin d × Bool

def turn (a : Letter d) : Equiv.Perm I :=
  if a.2 then L.act a.1 else (L.act a.1)⁻¹

def step (p : Fin d → I → Line) (a : Letter d) (i : I) : Line :=
  if a.2 then p a.1 i else (p a.1 (L.turn a i))⁻¹

def walk : Word d → Equiv.Perm I
  | [] => 1
  | a :: w => L.turn a * walk w

def acts (p : Fin d → I → Line) : Word d → I → Line
  | [], _ => 1
  | a :: w, i => L.step p a (L.walk w i) * acts p w i

variable {L} {s : Tuple d} (hs : L.Coherent s)
include hs

lemma twist_pos (p : Fin d → I → Line) (a : Fin d) (i : I) (u : ℝ) :
    L.twist s p a (L.box i u) = L.box (L.act a i) (p a i u) := by
  change s a (Recursion.paste L.sep (p a) (L.box i u)) = _
  rw [Recursion.paste_on, hs]

lemma twist_signed (p : Fin d → I → Line) (a : Letter d) (i : I) (u : ℝ) :
    signed (L.twist s p) a (L.box i u) = L.box (L.turn a i) (L.step p a i u) := by
  rcases a with ⟨a, _|_⟩
  · change (L.twist s p a).symm (L.box i u) =
      L.box ((L.act a).symm i) ((p a ((L.act a).symm i)).symm u)
    apply (L.twist s p a).injective
    rw [OrderIso.apply_symm_apply, twist_pos hs, Equiv.apply_symm_apply, OrderIso.apply_symm_apply]
  · exact twist_pos hs p a i u

lemma twist_word (p : Fin d → I → Line) (w : Word d) (i : I) (u : ℝ) :
    eval (L.twist s p) w (L.box i u) = L.box (L.walk w i) (L.acts p w i u) := by
  rw [apply_eval]
  induction w with
  | nil => rfl
  | cons a w ih =>
    change signed (L.twist s p) a (run (signed (L.twist s p)) w (L.box i u)) = _
    rw [ih, twist_signed hs, acts]
    rfl

lemma base_signed (a : Letter d) (i : I) (u : ℝ) :
    signed s a (L.box i u) = L.box (L.turn a i) u := by
  rcases a with ⟨a, _|_⟩
  · change (s a).symm (L.box i u) = L.box ((L.act a).symm i) u
    apply (s a).injective
    rw [OrderIso.apply_symm_apply, hs, Equiv.apply_symm_apply]
  · exact hs a i u

lemma base_word (w : Word d) (i : I) (u : ℝ) :
    eval s w (L.box i u) = L.box (L.walk w i) u := by
  rw [apply_eval]
  induction w with
  | nil => rfl
  | cons a w ih =>
    change signed s a (run (signed s) w (L.box i u)) = _
    rw [ih,base_signed hs]
    rfl

end Fibers
end K2180.Generic
