import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases

/-! One level of a permutation of the rooted ternary tree. -/
namespace K965

abbrev I := Fin 3
abbrev P := Equiv.Perm (List I)

def node (s : Equiv.Perm I) (f : I → P) : P where
  toFun
    | [] => []
    | i :: w => s i :: f i w
  invFun
    | [] => []
    | i :: w => s.symm i :: (f (s.symm i)).symm w
  left_inv w := by cases w <;> simp
  right_inv w := by cases w <;> simp

@[simp] theorem node_nil (s : Equiv.Perm I) (f : I → P) : node s f [] = [] := rfl

@[simp] theorem node_cons (s : Equiv.Perm I) (f : I → P) (i : I) (w : List I) :
    node s f (i :: w) = s i :: f i w := rfl

theorem node_inj {s t : Equiv.Perm I} {f h : I → P} :
    node s f = node t h ↔ s = t ∧ f = h := by
  constructor
  · intro e
    have eq (i : I) (w : List I) : s i = t i ∧ f i w = h i w :=
      List.cons.inj (congrArg (fun z : P => z (i :: w)) e)
    exact ⟨Equiv.ext fun i => (eq i []).1, funext fun i => Equiv.ext fun w => (eq i w).2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem node_mul (s t : Equiv.Perm I) (f h : I → P) :
    node s f * node t h = node (s * t) (fun i => f (t i) * h i) := by
  apply Equiv.ext
  intro w
  cases w <;> rfl

theorem node_inv (s : Equiv.Perm I) (f : I → P) :
    (node s f)⁻¹ = node s⁻¹ (fun i => (f (s⁻¹ i))⁻¹) := by
  apply Equiv.ext
  intro w
  cases w <;> rfl

@[simp] theorem node_one : node 1 (fun _ => 1) = 1 := by
  apply Equiv.ext
  intro w
  cases w <;> rfl

def grow (S : Set P) : Set P :=
  {g | ∃ (s : Equiv.Perm I) (f : I → P), (∀ i, f i ∈ S) ∧ g = node s f}

theorem grow_mono {S T : Set P} (h : S ⊆ T) : grow S ⊆ grow T := by
  rintro g ⟨s, f, hf, rfl⟩
  exact ⟨s, f, fun i => h (hf i), rfl⟩

def up (H : Subgroup P) : Subgroup P where
  carrier := grow (H : Set P)
  one_mem' := ⟨1, fun _ => 1, fun _ => H.one_mem, node_one.symm⟩
  mul_mem' := by
    rintro x y ⟨s, f, hf, rfl⟩ ⟨t, h, hh, rfl⟩
    exact ⟨s * t, _, fun i => H.mul_mem (hf (t i)) (hh i), node_mul s t f h⟩
  inv_mem' := by
    rintro g ⟨s, f, hf, rfl⟩
    exact ⟨s⁻¹, _, fun i => H.inv_mem (hf (s⁻¹ i)), node_inv s f⟩

end K965
