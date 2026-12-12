import K2180.GenericReach
import K2180.GenericMaintain
import K2180.Profiles

/-! One generic value is shared by every copy of the old parameter.
After inserting a chart in its source, each site can carry its own
independent new value. The two descriptions of the actual replacement
as a modification of site ports or of marked fibers agree globally. -/

noncomputable section
namespace K2180.Generic
open Set Function History Fibers Ports Local
open scoped Classical

variable {α T κ : Type} {d : ℕ} {s : Tuple d} {a : Fin d} {C : κ → Chart}
  {p : Unit → Line}

def common (B : Copies α T) : Copies α Unit where
  input := B.input
  output := B.output
  place _ := ()
  ins := B.ins
  outs := B.outs

theorem carries_common {B : Copies α T} {g : Line} {r : Line}
    (h : Carries B g (fun _ => r)) : Carries (common B) g (fun _ => r) := h

def fragment (A : Pattern α) (r : Recursion.Chart) : Pattern α where
  c j := (A.c j).comp r
  sep := fun _ _ _ _ e => A.sep e
  inside j z := A.inside j (r z)

lemma carries_fragment {U : Sites} {A D : Pattern α} {g r : Line}
    (h : Carries (Pattern.ports U A D) g (fun _ => r)) (q : Recursion.Chart) :
    Carries (Pattern.ports U (fragment A q)
      (fragment D ((Recursion.Chart.whole r).comp q))) g (fun _ => 1) :=
  fun j z => h j (q z)

namespace Insertion
variable {B : Copies α Unit} (D : Insertion s a B C p)

def bySite (P : α → T) (y : D.S) : T := P y.property.choose

lemma bySite_start (P : α → T) (j : α) (h : D.start j ∈ D.S) :
    D.bySite P ⟨D.start j,h⟩ = P j :=
  congrArg P (D.start_inj h.choose_spec)

lemma actual_start (P : α → T) (q : T → Line) (j : α) :
    actual (D.bySite P) q (D.start j) = q (P j) := by
  have hj : D.start j ∈ D.S := ⟨j,rfl⟩
  rw [actual,dite_eq_left hj,D.bySite_start]

lemma out_start {A : Copies α T} (carry : Carries A (D.lift a) (fun _ => 1))
    (hi : ∀ j z, A.input j z = D.inputs j (D.root z)) (j : α) (z : ℝ) :
    A.output j z = D.fibers.box (D.fibers.act a (D.start j)) z := by
  rw [← D.coherent a (D.start j) z]
  change A.output j z = D.lift a (D.box (D.start j) z)
  rw [D.box_start, ← hi]
  exact (carry j z).symm

def correspondence {A : Copies α T} (carry : Carries A (D.lift a) (fun _ => 1))
    (hi : ∀ j z, A.input j z = D.inputs j (D.root z)) :
    D.fibers.Corresponds a (D.bySite A.place) A where
  index j := ⟨D.start j,j,rfl⟩
  onto := by
    rintro ⟨i,j,rfl⟩
    exact ⟨j,rfl⟩
  place j := D.bySite_start _ j _
  input j z := (hi j z).trans (D.box_start j z).symm
  output := D.out_start carry hi

lemma install_eq {A : Copies α T} (carry : Carries A (D.lift a) (fun _ => 1))
    (hi : ∀ j z, A.input j z = D.inputs j (D.root z)) (q : T → Line) :
    D.fibers.install D.lift a D.S (actual (D.bySite A.place) q) =
      replace D.lift a A (fun _ => 1) q := by
  have he : actual (D.bySite A.place) (fun _ => 1) = (fun _ => 1) := by
    funext i
    simp [actual]
  rw [(D.correspondence carry hi).replacement carry q,he]
  rfl

variable {U : Sites} {A E : Pattern α}
  (G : Insertion s a (common (Pattern.ports U A E)) C p)

theorem replace_sites {A' E' : Pattern α} {r : Line}
    (carry : Carries (Pattern.ports U A' E') (G.lift a) (fun _ => r))
    (hi : ∀ j z, Pattern.boxes U A' j z = G.inputs j z) (q : U.T → Line) :
    G.fibers.install G.lift a G.S (actual (G.bySite Prod.fst) q) =
      replace G.lift a (Pattern.ports U (fragment A' G.root)
        (fragment E' ((Recursion.Chart.whole r).comp G.root))) (fun _ => 1) q :=
  G.install_eq (carries_fragment carry G.root) (fun j z => hi j (G.root z)) q

end Insertion
end K2180.Generic
