import Cartesian.State
import Mathlib.Tactic.Choose

set_option autoImplicit false
universe u
namespace Cartesian
open Subgroup

/-- One chosen normal piece per coordinate and its lower-rank inputs. -/
structure Layer (A : Family.{u}) where
  part : ∀ i, Piece (A.G i)
  lt : ∀ i j, (part i).source.rank j < A.rank i
  ok : ∀ i, Ready (part i).source

namespace Layer
variable {A : Family.{u}} (L : Layer A)

def child : Family.{u} where
  ι := Σ i, (L.part i).source.ι
  G j := (L.part j.1).source.G j.2
  str j := (L.part j.1).source.str j.2
  rank j := (L.part j.1).source.rank j.2

theorem ready : Ready L.child := fun j => L.ok j.1 j.2

def block (i : A.ι) (v : L.child.total) : (L.part i).source.total :=
  fun j => v ⟨i,j⟩

def root : Subgroup L.child.total where
  carrier := {v | ∀ i, L.block i v ∈ (L.part i).C}
  one_mem' := fun i => (L.part i).C.one_mem
  mul_mem' hx hy i := (L.part i).C.mul_mem (hx i) (hy i)
  inv_mem' hx i := (L.part i).C.inv_mem (hx i)

theorem normal : L.root.Normal where
  conj_mem _x hx g i := (L.part i).normal.conj_mem _ (hx i) (L.block i g)

def q : L.root →* A.total where
  toFun x i := (L.part i).q ⟨L.block i x, x.property i⟩
  map_one' := funext fun i => (L.part i).q.map_one
  map_mul' x y := by
    funext i
    exact (L.part i).q.map_mul ⟨L.block i x, x.property i⟩ ⟨L.block i y, y.property i⟩

theorem mem (x : A.total) : x ∈ L.q.range ↔ ∀ i, x i ∈ (L.part i).q.range := by
  constructor
  · rintro ⟨v,rfl⟩ i
    exact ⟨⟨L.block i v, v.property i⟩, rfl⟩
  · intro h
    have he (i : A.ι) : ∃ v : (L.part i).C, (L.part i).q v = x i := h i
    choose v hv using he
    let u : L.child.total := fun j => (v j.1).val j.2
    exact ⟨⟨u, fun i => (v i).property⟩, funext hv⟩

theorem image : L.q.range.Normal where
  conj_mem x hx g := (L.mem _).mpr fun i =>
    (L.part i).image.conj_mem _ ((L.mem x).mp hx i) (g i)

noncomputable def Q (v : L.child.total) : A.total := by
  classical
  exact fun i => if h : L.block i v ∈ (L.part i).C then (L.part i).q ⟨_, h⟩ else 1

theorem Q_eq (v : L.root) : L.Q v = L.q v := by
  classical
  funext i
  exact dite_eq_left (v.property i)

theorem lower (i : A.ι) (y z : L.child.total)
    (eq : ∀ j, L.child.rank j < A.rank i → y j = z j) : L.Q y i = L.Q z i := by
  have h : L.block i y = L.block i z := funext fun j => eq ⟨i,j⟩ (L.lt i j)
  classical
  exact congrArg (fun v => if h : v ∈ (L.part i).C then (L.part i).q ⟨v,h⟩ else 1) h

end Layer

theorem layers {A : Family.{u}} (h : Ready A) (x : A.total) :
    ∃ L R : Layer A, ∃ z ∈ center A.total, ∃ a ∈ L.q.range,
      ∃ b ∈ R.q.range, x = z * a * b := by
  have hx (i : A.ι) : ∃ l r : Piece (A.G i), (∀ j, l.source.rank j < A.rank i) ∧
      (∀ j, r.source.rank j < A.rank i) ∧ Ready l.source ∧ Ready r.source ∧
      (∃ z ∈ center (A.G i), ∃ a ∈ l.q.range, ∃ b ∈ r.q.range, x i = z * a * b) := by
    have extract {G : Type u} [Group G] {o : Ordinal.{u}} (hg : Ranked o G) (y : G) :
        ∃ l r : Piece G, (∀ j, l.source.rank j < o) ∧ (∀ j, r.source.rank j < o) ∧
          Ready l.source ∧ Ready r.source ∧ Cover y l r := by
      cases hg with
      | build l r hc hl hr il ir => exact ⟨l y,r y,hl y,hr y,il y,ir y,hc y⟩
    exact extract (h i) (x i)
  choose l r hl hr il ir z hz a ha b hb eq using hx
  let L : Layer A := ⟨l,hl,il⟩
  let R : Layer A := ⟨r,hr,ir⟩
  refine ⟨L,R,z,?_,a,(L.mem _).mpr ha,b,(R.mem _).mpr hb,funext eq⟩
  exact mem_center_iff.mpr fun g => funext fun i => mem_center_iff.mp (hz i) (g i)

end Cartesian
