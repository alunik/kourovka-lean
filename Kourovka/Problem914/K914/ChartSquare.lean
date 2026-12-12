import K914.ChartCover
import K914.PairOps

/-! # Primary subrings and commutators of matched lifts -/

set_option autoImplicit false

open scoped commutatorElement

namespace K914
open PairOps

variable {R : Type*} [NonUnitalCommRing R]

/-- The subring of elements of additive p-power order. -/
def pRing (R : Type*) [NonUnitalCommRing R] (p : ℕ) : NonUnitalSubring R where
  carrier := {x | AddPi {p} x}
  zero_mem' := addPi_zero _ _
  add_mem' := fun h₁ h₂ => AddPi.add h₁ h₂
  neg_mem' := fun h => AddPi.neg h
  mul_mem' := fun {x _} _ hy => AddPi.map hy (AddMonoid.End.mulLeft x)

@[simp] theorem mem_pRing {p : ℕ} {x : R} : x ∈ pRing R p ↔ AddPi {p} x := Iff.rfl

private def prods (M : NonUnitalSubring R) : Set R := {z | ∃ x ∈ M, ∃ y ∈ M, x*y = z}

private theorem span_le (M : NonUnitalSubring R) :
    AddSubgroup.closure (prods M) ≤ M.toAddSubgroup := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨_,hx,_,hy,rfl⟩
  exact M.mul_mem hx hy

/-- Additive span of products of two elements of M. -/
def square (M : NonUnitalSubring R) : NonUnitalSubring R where
  carrier := AddSubgroup.closure (prods M)
  zero_mem' := (AddSubgroup.closure _).zero_mem
  add_mem' := (AddSubgroup.closure _).add_mem
  neg_mem' := (AddSubgroup.closure _).neg_mem
  mul_mem' := fun {x y} hx hy =>
    AddSubgroup.subset_closure (k := prods M) ⟨x,span_le M hx,y,span_le M hy,rfl⟩

theorem square_le (M : NonUnitalSubring R) : square M ≤ M := span_le M

theorem mul_mem_square {M : NonUnitalSubring R} {x y : R} (hx : x ∈ M) (hy : y ∈ M) :
    x*y ∈ square M := AddSubgroup.subset_closure (k := prods M) ⟨x,hx,y,hy,rfl⟩

theorem square_induction {M : NonUnitalSubring R} {P : R → Prop}
    (mul : ∀ x ∈ M, ∀ y ∈ M, P (x*y)) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y)) (neg : ∀ x, P x → P (-x))
    {z : R} (hz : z ∈ square M) : P z := by
  change z ∈ AddSubgroup.closure (prods M) at hz
  induction hz using AddSubgroup.closure_induction with
  | mem z hz => obtain ⟨x,hx,y,hy,rfl⟩ := hz; exact mul x hx y hy
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy
  | neg x _ hx => exact neg x hx

namespace PairChart
variable {G : Type*} [Group G] {A B : Subgroup G} (C : PairChart A B R)

theorem comm_lift_lift (x y : R) : C.comm (C.a x) (C.b y) = -(x*y) := by
  rw [C.comm_lift_right]
  change -(C.left (C.a x) y - y) = _
  rw [C.left_lift, add_sub_cancel_left]

theorem emb_mul (x y : R) :
    C.emb (Multiplicative.ofAdd (-(x*y))) = ⁅(C.a x : G), (C.b y : G)⁆ := by
  rw [← C.comm_lift_lift, C.comm_val]

theorem comm_inv_left (u : A) (v : B) : C.comm u⁻¹ v = -(C.left u⁻¹ (C.comm u v)) := by
  apply Multiplicative.ofAdd.injective
  apply C.emb_inj
  change C.emb (Multiplicative.ofAdd (C.comm u⁻¹ v)) =
    C.emb ((Multiplicative.ofAdd (C.left u⁻¹ (C.comm u v)))⁻¹)
  rw [map_inv, C.comm_val, C.left_conj, C.comm_val, Subgroup.coe_inv,
    commutatorElement_def, commutatorElement_def]
  group

theorem swap_comm_lift {u u' : A} {v v' : B}
    (he : (v : G) * u = (u' : G) * v') :
    C.a (C.comm u⁻¹ v) = u⁻¹ * u' := by
  rw [C.comm_inv_left]
  exact (C.swap_lift he).1

include C in
theorem pRing_ann (p : ℕ) (ht : ∀ z : R, IsOfFinAddOrder z)
    (x : R) (hx : x ∈ pRing R p) (hv : ∀ y ∈ pRing R p, x*y = 0) : x = 0 := by
  apply C.ann x
  intro y
  let y₁ := (primary {p} (Multiplicative.ofAdd y)).toAdd
  let y₂ := (primary ({p}ᶜ) (Multiplicative.ofAdd y)).toAdd
  have h₁ : y₁ ∈ pRing R p := primary_piElem {p} (Multiplicative.ofAdd y)
  have h₂ : AddPi ({p}ᶜ) y₂ := primary_piElem ({p}ᶜ) (Multiplicative.ofAdd y)
  have he : y₁ + y₂ = y := congrArg Multiplicative.toAdd
    (primary_mul_compl {p} (x := Multiplicative.ofAdd y) (ht y))
  have hzero : x * y₂ = 0 := by
    have hxp : AddPi {p} (x * y₂) := (mem_pRing.mp hx).map (AddMonoid.End.mulRight y₂)
    have hxy : AddPi ({p}ᶜ) (x * y₂) := h₂.map (AddMonoid.End.mulLeft x)
    exact ((addPi_iff _ _).mp hxp).eq_one_of_disjoint
      ((addPi_iff _ _).mp hxy) disjoint_compl_right
  calc
    x * y = x * (y₁ + y₂) := congrArg (x * ·) he.symm
    _ = 0 := by rw [mul_add, hv y₁ h₁, hzero, add_zero]

include C in
theorem square_vanish (p : ℕ) (ht : ∀ z : R, IsOfFinAddOrder z)
    (hm : ∀ x ∈ square (pRing R p), ∀ y ∈ square (pRing R p), x*y = 0) :
    ∀ z : R, AddPi {p} z → z = 0 := by
  let M := pRing R p
  have step (u : R) (hu : u ∈ square M) : u = 0 := by
    apply C.pRing_ann p ht u (square_le M hu)
    intro v hv
    apply C.pRing_ann p ht _ (M.mul_mem (square_le M hu) hv)
    intro w hw
    rw [mul_assoc]
    exact hm u hu (v*w) (mul_mem_square hv hw)
  intro z hz
  exact C.pRing_ann p ht z hz (fun y hy => step _ (mul_mem_square hz hy))

end PairChart
end K914

