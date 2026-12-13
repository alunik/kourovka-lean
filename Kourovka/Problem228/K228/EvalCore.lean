import K228.Word
import Mathlib.Algebra.Order.Hom.Monoid
import Mathlib.Algebra.Order.Group.End
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Order.WellFoundedSet
import Mathlib.Algebra.Star.Basic

/-! The translation and lamp components at a single fixed level.
The coefficient monoid need not be a group. -/
namespace K228

@[ext] structure Eval (X M : Type*) where
  b : X
  f : X → M

namespace Eval
variable {X M : Type*} [AddCommGroup X] [Monoid M]

instance : One (Eval X M) := ⟨⟨0, fun _ => 1⟩⟩
instance : Mul (Eval X M) :=
  ⟨fun p q => ⟨p.b + q.b, fun z => p.f z * q.f (z - p.b)⟩⟩

@[simp] theorem one_b : (1 : Eval X M).b = 0 := rfl
@[simp] theorem one_f (z : X) : (1 : Eval X M).f z = 1 := rfl
@[simp] theorem mul_b (p q : Eval X M) : (p * q).b = p.b + q.b := rfl
theorem mul_f (p q : Eval X M) (z : X) :
    (p * q).f z = p.f z * q.f (z - p.b) := rfl

instance : Monoid (Eval X M) where
  mul_assoc a b c := by
    ext z
    · exact add_assoc _ _ _
    · simp only [mul_f, mul_b, mul_assoc, sub_add_eq_sub_sub]
  mul_one a := by ext z <;> simp [mul_f]
  one_mul a := by ext z <;> simp [mul_f]

section Star
variable [StarMul M]

instance : Star (Eval X M) := ⟨fun p => ⟨-p.b, fun z => star (p.f (z + p.b))⟩⟩

@[simp] theorem star_b (p : Eval X M) : (star p).b = -p.b := rfl
theorem star_f (p : Eval X M) (z : X) :
    (star p).f z = star (p.f (z + p.b)) := rfl

instance : StarMul (Eval X M) where
  star_involutive p := by ext z <;> simp [star_f]
  star_mul p q := by
    ext z
    · simp [add_comm]
    · simp only [star_f, mul_f, mul_b, star_b, star_mul, sub_neg_eq_add,
        show z + (p.b + q.b) = z + q.b + p.b by rw [add_comm p.b, add_assoc],
        add_sub_cancel_right]
end Star

section Ordered
variable [LinearOrder X]

def delta (a : M) : Eval X M := ⟨0, fun z => if z = 0 then a else 1⟩

@[simp] theorem delta_b (a : M) : (delta (X := X) a).b = 0 := rfl
theorem delta_f (a : M) (z : X) :
    (delta a).f z = if z = 0 then a else 1 := rfl
@[simp] theorem delta_f_zero (a : M) : (delta a).f (0 : X) = a := by simp [delta_f]

@[simp] theorem delta_one : (delta (X := X) (1 : M)) = 1 := by
  ext z <;> simp [delta_f]

@[simp] theorem delta_mul (a b : M) :
    delta (X := X) (a * b) = delta a * delta b := by
  ext z
  · simp
  · by_cases h : z = 0 <;> simp [mul_f, delta_f, h]

@[simp] theorem star_delta [StarMul M] (a : M) :
    star (delta (X := X) a) = delta (star a) := by
  ext z
  · simp
  · by_cases h : z = 0 <;> simp [star_f, delta_f, h]

def reindex (l : X ≃+o X) (p : Eval X M) : Eval X M :=
  ⟨l p.b, fun z => p.f (l.symm z)⟩

omit [Monoid M] in
@[simp] theorem reindex_b (l : X ≃+o X) (p : Eval X M) :
    (reindex l p).b = l p.b := rfl
omit [Monoid M] in
theorem reindex_f (l : X ≃+o X) (p : Eval X M) (z : X) :
    (reindex l p).f z = p.f (l.symm z) := rfl

@[simp] theorem reindex_one (l : X ≃+o X) :
    reindex l (1 : Eval X M) = 1 := by ext z <;> simp [reindex_f]

theorem reindex_mul (l : X ≃+o X) (p q : Eval X M) :
    reindex l (p * q) = reindex l p * reindex l q := by
  ext z <;> simp [mul_f, reindex_f]

@[simp] theorem reindex_delta (l : X ≃+o X) (a : M) :
    reindex l (delta a) = delta a := by
  ext z <;> simp [reindex_f, delta_f]

@[simp] theorem star_reindex [StarMul M] (l : X ≃+o X) (p : Eval X M) :
    star (reindex l p) = reindex l (star p) := by
  ext z <;> simp [reindex_f, star_f]

omit [Monoid M] in
@[simp] theorem reindex_id (p : Eval X M) : reindex 1 p = p := rfl

omit [Monoid M] in
theorem reindex_comp (l k : X ≃+o X) (p : Eval X M) :
    reindex (l * k) p = reindex l (reindex k p) := rfl

/-- Only the support of the lamp is constrained. -/
def WF (p : Eval X M) : Prop := Set.IsWF {z | p.f z ≠ 1}

theorem wf_delta (a : M) : (delta (X := X) a).WF := by
  refine (Set.isWF_singleton (a := (0:X))).mono ?_
  intro z hz
  by_contra h
  change z ≠ 0 at h
  exact hz (by simp [delta_f, h])

theorem wf_one : (1 : Eval X M).WF := by simpa using (wf_delta (X := X) (1 : M))

theorem WF.reindex {p : Eval X M} (hp : p.WF) (l : X ≃+o X) :
    (Eval.reindex l p).WF := wf_pre hp l.symm.strictMono

theorem WF.mul [IsOrderedAddMonoid X] {p q : Eval X M} (hp : p.WF) (hq : q.WF) :
    (p * q).WF := by
  have hs : StrictMono (fun z : X => z - p.b) := fun _ _ h => sub_lt_sub_right h _
  unfold WF at hp hq ⊢
  refine (hp.union (wf_pre hq hs)).mono ?_
  intro z hz
  change p.f z ≠ 1 ∨ q.f (z - p.b) ≠ 1
  by_cases h : p.f z = 1
  · exact Or.inr (fun h' => hz (by rw [mul_f, h, h', one_mul]))
  · exact Or.inl h

end Ordered
end Eval
end K228
