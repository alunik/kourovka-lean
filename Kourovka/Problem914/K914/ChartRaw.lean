import K914.ChartBase
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel

set_option autoImplicit false
open scoped commutatorElement
noncomputable section

namespace K914.ChartAux
variable {G : Type*} [Group G]

abbrev Der (A B : Subgroup G) : Subgroup G := ⁅A ⊔ B, A ⊔ B⁆
abbrev Row (A B : Subgroup G) := Additive (Der A B)

/-- Input to the two-factor chart construction. -/
class Setup (A B : Subgroup G) : Prop where
  abA : ∀ a ∈ A, ∀ a' ∈ A, Commute a a'
  abB : ∀ b ∈ B, ∀ b' ∈ B, Commute b b'
  split : ∀ g ∈ A ⊔ B, ∃ a ∈ A, ∃ b ∈ B, g = a * b
  disj : Disjoint A B
  abD : ∀ x ∈ Der A B, ∀ y ∈ Der A B, Commute x y
  fixA : ∀ x ∈ Der A B, (∀ a ∈ A, Commute a x) → x = 1
  fixB : ∀ x ∈ Der A B, (∀ b ∈ B, Commute b x) → x = 1

variable {A B : Subgroup G}

def val (x : Row A B) : G := (x.toMul : G)
theorem mem (x : Row A B) : val x ∈ Der A B := x.toMul.property
theorem inj : Function.Injective (val (A := A) (B := B)) :=
  fun _ _ h => Additive.toMul.injective (Subtype.ext h)
@[simp] theorem val_zero : val (0 : Row A B) = 1 := rfl
@[simp] theorem val_add (x y : Row A B) : val (x + y) = val x * val y := rfl
@[simp] theorem val_neg (x : Row A B) : val (-x) = (val x)⁻¹ := rfl
@[simp] theorem val_sub (x y : Row A B) : val (x - y) = val x * (val y)⁻¹ := by
  rw [sub_eq_add_neg, val_add, val_neg]

variable [h : Setup A B]
scoped instance rowAddComm : AddCommGroup (Row A B) where
  __ := (inferInstance : AddGroup (Row A B))
  add_comm x y := inj (h.abD _ (mem x) _ (mem y)).eq

def emb : Multiplicative (Row A B) →* G :=
  { toFun := fun x => val x.toAdd
    map_one' := rfl
    map_mul' := fun _ _ => rfl }

omit h in
theorem emb_range : (emb (A := A) (B := B)).range = Der A B := by
  ext g
  constructor
  · rintro ⟨x,rfl⟩
    exact mem x.toAdd
  · intro hg
    exact ⟨Multiplicative.ofAdd (Additive.ofMul (⟨g,hg⟩ : Der A B)), rfl⟩

def act (A B : Subgroup G) [Setup A B] : ↥(A ⊔ B) →* AddMonoid.End (Row A B) where
  toFun g :=
    { toFun := fun x => Additive.ofMul (⟨(g:G) * val x * (g:G)⁻¹, by
        have hx := Subgroup.commutator_le_self (A ⊔ B) (mem x)
        have hm := (Der A B).mul_mem
          (Subgroup.commutator_mem_commutator g.property hx) (mem x)
        simpa only [commutatorElement_def, inv_mul_cancel_right] using hm⟩ : Der A B)
      map_zero' := inj (by change (g:G) * (1:G) * (g:G)⁻¹ = 1; group)
      map_add' := fun x y => inj (by
        change (g:G) * (val x * val y) * (g:G)⁻¹ =
          (g:G) * val x * (g:G)⁻¹ * ((g:G) * val y * (g:G)⁻¹)
        group) }
  map_one' := AddMonoid.End.ext _ fun x => inj (by
    change (1:G) * val x * (1:G)⁻¹ = val x
    group)
  map_mul' := fun g k => AddMonoid.End.ext _ fun x => inj (by
    change (g:G) * k * val x * ((g:G) * k)⁻¹ =
      (g:G) * ((k:G) * val x * (k:G)⁻¹) * (g:G)⁻¹
    group)

def left (A B : Subgroup G) [Setup A B] : A →* AddMonoid.End (Row A B) :=
  (act A B).comp (Subgroup.inclusion le_sup_left)
def right (A B : Subgroup G) [Setup A B] : B →* AddMonoid.End (Row A B) :=
  (act A B).comp (Subgroup.inclusion le_sup_right)

theorem left_val (u : A) (x : Row A B) :
    val (left A B u x) = (u:G) * val x * (u:G)⁻¹ := rfl
theorem right_val (v : B) (x : Row A B) :
    val (right A B v x) = (v:G) * val x * (v:G)⁻¹ := rfl

def comm (u : A) (v : B) : Row A B := Additive.ofMul
  (⟨⁅(u:G), (v:G)⁆, Subgroup.commutator_mem_commutator
    (show (u:G) ∈ A ⊔ B from (show A ≤ A ⊔ B from le_sup_left) u.property)
    (show (v:G) ∈ A ⊔ B from (show B ≤ A ⊔ B from le_sup_right) v.property)⟩ : Der A B)

omit h in
theorem val_comm (u : A) (v : B) : val (comm u v) = ⁅(u:G), (v:G)⁆ := rfl

theorem commute (u : A) (v : B) : Commute (left A B u) (right A B v) := by
  apply AddMonoid.End.ext
  intro x
  change left A B u (right A B v x) = right A B v (left A B u x)
  apply inj
  rw [left_val, right_val, right_val, left_val]
  have he := (h.abD _ (mem (comm u v)) _ (mem (right A B v (left A B u x)))).mul_inv_cancel
  rw [val_comm, commutatorElement_def, right_val, left_val] at he
  rw [← he]
  group

end K914.ChartAux

