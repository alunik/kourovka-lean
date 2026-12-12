import K914.ChartMatch

set_option autoImplicit false
open scoped commutatorElement
noncomputable section
namespace K914.ChartAux
variable {G : Type*} [Group G] {A B : Subgroup G} [h : Setup A B]

def prod (x y : Row A B) : Row A B := (left A B (a x) - 1) y

theorem prod_symm (x y : Row A B) : prod x y = prod y x := by
  have e := comm_lift_left x (b y)
  rw [comm_lift_right, ← same] at e
  exact neg_injective e

theorem prod_add (x y z : Row A B) : prod x (y + z) = prod x y + prod x z :=
  map_add (left A B (a x) - 1) _ _

theorem left_prod (u : A) (x y : Row A B) :
    left A B u (prod x y) = prod x (left A B u y) := by
  have e := congrArg (fun f : AddMonoid.End (Row A B) => f y) (commute u (b x)).eq
  change left A B u (right A B (b x) y) = right A B (b x) (left A B u y) at e
  rw [← same] at e
  change left A B u (left A B (a x) y - y) =
    left A B (a x) (left A B u y) - left A B u y
  rw [map_sub, e]

theorem right_prod (v : B) (x y : Row A B) :
    right A B v (prod x y) = prod x (right A B v y) := by
  have e := congrArg (fun f : AddMonoid.End (Row A B) => f y) (commute (a x) v).eq
  change left A B (a x) (right A B v y) = right A B v (left A B (a x) y) at e
  change right A B v (left A B (a x) y - y) =
    left A B (a x) (right A B v y) - right A B v y
  rw [map_sub, e]

theorem prod_assoc (x y z : Row A B) : prod (prod x y) z = prod x (prod y z) := by
  rw [prod_symm _ z, prod_symm y z]
  change left A B (a z) (prod x y) - prod x y = prod x (left A B (a z) y - y)
  rw [left_prod]
  exact (map_sub (left A B (a x) - 1) _ _).symm

@[instance_reducible] def ring (A B : Subgroup G) [Setup A B] : NonUnitalCommRing (Row A B) where
  __ := (inferInstance : AddCommGroup (Row A B))
  mul := prod
  mul_comm := prod_symm
  mul_assoc := prod_assoc
  left_distrib := prod_add
  right_distrib x y z := by
    change prod (x + y) z = prod x z + prod y z
    rw [prod_symm (x + y), prod_add, prod_symm z x, prod_symm z y]
  mul_zero x := map_zero (left A B (a x) - 1)
  zero_mul x := (prod_symm 0 x).trans (map_zero (left A B (a x) - 1))

theorem left_lift (x y : Row A B) : left A B (a x) y = y + prod x y := by
  change left A B (a x) y = y + (left A B (a x) y - y)
  abel

theorem right_lift (x y : Row A B) : right A B (b x) y = y + prod x y := by
  rw [← same, left_lift]

theorem adj_lifts (x y : Row A B) :
    a (x + y + prod x y) = a x * a y ∧ b (x + y + prod x y) = b x * b y := by
  apply lift_unique
  rw [add_assoc, ← left_lift, add_comm, val_add, left_val, lift y, lift x,
    Subgroup.coe_mul, Subgroup.coe_mul]
  group

theorem comm_prod (u : A) (v : B) (x : Row A B) :
    prod (comm u v) x = -(((left A B u - 1) * (right A B v - 1)) x) := by
  rw [prod_symm]
  unfold prod
  rw [twistA, comm_lift_left, map_neg]
  rfl

theorem fixedA (x : Row A B) (e : ∀ u : A, (left A B u - 1) x = 0) : x = 0 := by
  apply inj
  rw [val_zero]
  apply h.fixA _ (mem x)
  intro u hu
  have he : left A B ⟨u,hu⟩ x = x := sub_eq_zero.mp (e ⟨u,hu⟩)
  have he' := congrArg val he
  rw [left_val] at he'
  exact mul_inv_eq_iff_eq_mul.mp he'

theorem fixedB (x : Row A B) (e : ∀ v : B, (right A B v - 1) x = 0) : x = 0 := by
  apply inj
  rw [val_zero]
  apply h.fixB _ (mem x)
  intro v hv
  have he : right A B ⟨v,hv⟩ x = x := sub_eq_zero.mp (e ⟨v,hv⟩)
  have he' := congrArg val he
  rw [right_val] at he'
  exact mul_inv_eq_iff_eq_mul.mp he'

theorem ann (x : Row A B) (e : ∀ y : Row A B, prod x y = 0) : x = 0 := by
  apply fixedB
  intro v
  apply fixedA
  intro u
  have he := e (comm u v)
  rw [prod_symm, comm_prod, neg_eq_zero] at he
  exact he

theorem comm_zero (u : A) (v : B)
    (e : left A B u = 1 ∨ right A B v = 1) : Commute (u : G) (v : G) := by
  have hm : comm u v = 0 := by
    apply ann
    intro x
    rw [comm_prod]
    rcases e with he | he <;> simp [he]
  apply commutatorElement_eq_one_iff_commute.mp
  rw [← val_comm, hm, val_zero]

theorem left_inj (hcA : ∀ u ∈ A, (∀ v ∈ B, v * u * v⁻¹ ∈ A) → u = 1) :
    Function.Injective (left A B) := by
  intro u v huv
  have he : left A B (u * v⁻¹) = 1 := by rw [map_mul, huv, ← map_mul, mul_inv_cancel, map_one]
  have hz : ((u * v⁻¹ : A) : G) = 1 := by
    apply hcA _ (u * v⁻¹).property
    intro t ht
    have hcomm := comm_zero (u * v⁻¹) (⟨t,ht⟩ : B) (Or.inl he)
    rw [hcomm.symm.mul_inv_cancel]
    exact (u * v⁻¹).property
  exact mul_inv_eq_one.mp (Subtype.ext hz)

theorem right_inj (hcB : ∀ v ∈ B, (∀ u ∈ A, u * v * u⁻¹ ∈ B) → v = 1) :
    Function.Injective (right A B) := by
  intro u v huv
  have he : right A B (u * v⁻¹) = 1 := by rw [map_mul, huv, ← map_mul, mul_inv_cancel, map_one]
  have hz : ((u * v⁻¹ : B) : G) = 1 := by
    apply hcB _ (u * v⁻¹).property
    intro t ht
    have hcomm := comm_zero (⟨t,ht⟩ : A) (u * v⁻¹) (Or.inr he)
    rw [hcomm.mul_inv_cancel]
    exact (u * v⁻¹).property
  exact mul_inv_eq_one.mp (Subtype.ext hz)

end K914.ChartAux

