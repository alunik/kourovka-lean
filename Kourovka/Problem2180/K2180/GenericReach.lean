import K2180.GenericGerm
import K2180.GenericInstall
import K2180.GenericGuard
import K2180.Cover

/-! Choose charts on the smaller orbit reached from occurrences by actual
tuple words. Equality of two such paths lifts by the germ axiom. This needs
only one open chart over the base point, with no choice of affine coordinates
on any other fiber. Signed occurrences work with precisely the same argument. -/

noncomputable section
namespace K2180.Generic
open Set Filter Topology Function Ports History Fibers Correction
open scoped Classical

variable {α κ : Type} {d : ℕ} {C : κ → Chart} {B : Copies α Unit}
  {s : Tuple d} {a : Fin d} {p : Unit → Line}

structure Insertion (s : Tuple d) (a : Fin d) (B : Copies α Unit) (C : κ → Chart)
    (p : Unit → Line) where
  carry : Carries B (s a) p
  f : Env Unit
  x : ℝ
  good : Good s a B C f x
  cover : Cover
  lift : Tuple d
  letters : cover.Marks (marked s a B p f) lift
  inputs : α → Recursion.Chart
  hi : ∀ j, cover.maps (B.input j) (inputs j)
  root : Recursion.Chart
  hroot : ∀ z, cover.π (root z) = x

namespace Insertion
variable (D : Insertion s a B C p)

abbrev base : Tuple d := marked s a B p D.f

def I : Set ℝ := {y | ∃ (w : Word d) (j : α), eval D.base w (B.input j D.x) = y}

def point (w : Word d) (j : α) : D.I :=
  ⟨eval D.base w (B.input j D.x),w,j,rfl⟩

def start (j : α) : D.I :=
  ⟨B.input j D.x,[],j,by rw [apply_eval]; rfl⟩

lemma countable [Countable α] : D.I.Countable := by
  apply (countable_range (fun z : Word d × α => (D.point z.1 z.2).val)).mono
  rintro y ⟨w,j,rfl⟩
  exact ⟨(w,j),rfl⟩

lemma action (b : Fin d) (y : ℝ) : D.base b y ∈ D.I ↔ y ∈ D.I := by
  constructor
  · rintro ⟨w,j,he⟩
    refine ⟨(b,false)::w,j,?_⟩
    rw [apply_eval] at he ⊢
    change (D.base b).symm (run (signed D.base) w (B.input j D.x)) = _
    rw [he,OrderIso.symm_apply_apply]
  · rintro ⟨w,j,rfl⟩
    refine ⟨(b,true)::w,j,?_⟩
    rw [apply_eval,apply_eval]
    rfl

def perm (b : Fin d) := permOn _ (D.base b) (D.action b)

def via (w : Word d) (j : α) : Recursion.Chart :=
  (Recursion.Chart.whole (eval D.lift w)).comp ((D.inputs j).comp D.root)

lemma via_apply (w : Word d) (j : α) (z : ℝ) :
    D.via w j z = eval D.lift w (D.inputs j (D.root z)) := rfl

lemma via_collapse (w : Word d) (j : α) (z : ℝ) :
    D.cover.π (D.via w j z) = eval D.base w (B.input j D.x) := by
  rw [via_apply,D.cover.proj (D.letters.eval_map w),D.cover.proj (D.hi j),D.hroot]

lemma via_eq {u v : Word d} {i j : α}
    (he : eval D.base u (B.input i D.x) = eval D.base v (B.input j D.x)) (z : ℝ) :
    D.via u i z = D.via v j z := by
  have hg := D.good.1.same (D.good.word D.carry i u) (D.good.word D.carry j v) he
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp hg
  exact D.cover.germ (D.cover.comp (D.letters.eval_map u) (D.hi i))
    (D.cover.comp (D.letters.eval_map v) (D.hi j)) U ho (fun _ hy => hU hy)
    (show D.cover.π (D.root z) ∈ U from (D.hroot z).symm ▸ hx)

def box (i : D.I) : Recursion.Chart :=
  D.via i.property.choose i.property.choose_spec.choose

lemma box_eq (i : D.I) {w : Word d} {j : α}
    (he : eval D.base w (B.input j D.x) = i.val) (z : ℝ) :
    D.box i z = D.via w j z :=
  D.via_eq (i.property.choose_spec.choose_spec.trans he.symm) z

lemma collapse (i : D.I) (z : ℝ) : D.cover.π (D.box i z) = i.val :=
  (D.via_collapse _ _ z).trans i.property.choose_spec.choose_spec

lemma sep : Recursion.Separated D.box := by
  intro i j y z he
  exact Subtype.ext ((D.collapse i y).symm.trans ((congrArg D.cover.π he).trans (D.collapse j z)))

def fibers : Fibers D.I d := ⟨D.box,D.sep,D.perm⟩

theorem labelled : D.fibers.Labelled D.base (fun y => y.val) := by
  intro b y
  rfl

theorem coherent : D.fibers.Coherent D.lift := by
  intro b i z
  obtain ⟨w,j,he⟩ := i.property
  have ht : eval D.base ((b,true)::w) (B.input j D.x) = (D.perm b i).val := by
    rw [apply_eval] at he ⊢
    exact congrArg (D.base b) he
  change D.lift b (D.box i z) = D.box (D.perm b i) z
  rw [D.box_eq i he, D.box_eq _ ht, via_apply, via_apply, apply_eval,apply_eval]
  rfl

lemma box_start (j : α) (z : ℝ) : D.box (D.start j) z = D.inputs j (D.root z) := by
  rw [D.box_eq _ (w := []) (j := j) (by rw [apply_eval]; rfl),via_apply,apply_eval]
  rfl

def li (i : D.I) : ℤ := height (system s a C B) D.f () D.x i.val

lemma binary (i : D.I) : D.li i = 0 ∨ D.li i = 1 := height_binary _ _ _ _ _

def S : Set D.I := range D.start

lemma start_inj : Injective D.start := fun _ _ h => B.ins (congrArg Subtype.val h)

lemma active (i : D.I) : i ∈ D.S ↔ AtCall B () D.x i.val := by
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨j,Subsingleton.elim _ _,rfl⟩
  · rintro ⟨j,_,he⟩
    exact ⟨j,Subtype.ext he⟩

lemma cost_eq (b : Fin d) (i : D.I) :
    mark a D.S b i = D.li (D.fibers.act b i) - D.li i := by
  have eq : mark a D.S b i = cost B a () D.x b i.val := by
    by_cases h : b = a <;> simp [mark,D.active,cost,weight,h]
  exact eq.trans ((marked_passage D.carry C D.f () D.x b i.val).count D.good.1)

end Insertion
end K2180.Generic
