import K1254.Term
import K1254.Statement
import Mathlib.Order.Lattice
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Set.Countable

namespace K1254
noncomputable section
variable {I : Type}

def T.used (t : T I) : Set I :=
  match t with
  | .var i => {i}
  | .zero => ∅
  | .add a b | .sup a b | .inf a b => a.used ∪ b.used
  | .neg a => a.used

theorem T.count (t : T I) : t.used.Countable := by
  induction t with
  | var i => exact Set.countable_singleton _
  | zero => exact Set.countable_empty
  | neg a h => exact h
  | add a b h k | sup a b h k | inf a b h k => exact h.union k

theorem T.agree (t : T I) {w v : I → W} (h : ∀ i ∈ t.used, w i = v i) :
    t.eval w = t.eval v := by
  induction t with
  | var i => exact h i rfl
  | zero => rfl
  | neg a ih => simp only [eval, ih h]
  | add a b ha hb | inf a b ha hb | sup a b ha hb =>
    simp only [eval, ha (fun i hi => h i (.inl hi)), hb (fun i hi => h i (.inr hi))]

def words (I : Type) : AddSubgroup ((I → W) → W) where
  carrier := Set.range (T.eval (I := I))
  zero_mem' := ⟨.zero, rfl⟩
  add_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨.add s t, rfl⟩
  neg_mem' := by
    rintro _ ⟨s,rfl⟩
    exact ⟨.neg s, rfl⟩

abbrev Gr (I : Type) := ↥(words I)

instance : Lattice (Gr I) := by
  apply Subtype.lattice
  · rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨.sup s t, rfl⟩
  · rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨.inf s t, rfl⟩

instance : AddLeftMono (Gr I) where
  elim a _x _y h w := add_le_add_right (h w) (a.1 w)
instance : AddRightMono (Gr I) where
  elim a _x _y h w := add_le_add_left (h w) (a.1 w)

theorem gr_swap (u v : Gr I) (hu : 0 ≤ u) (hv : 0 ≤ v) : u+v ≤ v+v+(u+u) :=
  fun w => W.swap _ _ (hu w) (hv w)

def gen (i : I) : Gr I := ⟨fun w => w i ⊔ 0, ⟨.sup (.var i) .zero, rfl⟩⟩
theorem gen_nn (i : I) : 0 ≤ gen i := fun _ => le_sup_right
end
end K1254
