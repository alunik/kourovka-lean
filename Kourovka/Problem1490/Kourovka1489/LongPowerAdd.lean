import Kourovka1489.Power

/-!
# Class-two addition and conjugation

If commutators are central and have exponent dividing 2k+1, multiplying
a product by the k-th power of its commutator gives an abelian operation.
This file constructs that abelian group and proves the endomorphism
identity for the action on it.
-/

namespace Kourovka1489.LongPower

open scoped commutatorElement

universe u

/-- Class at most two with a specified odd exponent for the commutators. -/
structure ClassTwo (A : Type u) [Group A] where
  k : ℕ
  cent : ∀ x y z : A, Commute x ⁅y,z⁆
  expo : ∀ x y : A, ⁅x,y⁆^(2*k+1) = 1

variable {A : Type u} [Group A]

namespace ClassTwo

variable (P : ClassTwo A)

def op (x y : A) := x * y * ⁅x,y⁆^P.k

theorem op_comm (x y : A) : P.op x y = P.op y x := by
  have hxy : x*y = y*x*⁅x,y⁆ := by
    rw [(P.cent (y*x) x y).eq, commutatorElement_def]
    group
  have e : ⁅x,y⁆ * ⁅x,y⁆^P.k = (⁅x,y⁆^P.k)⁻¹ := by
    rw [← mul_eq_one_iff_eq_inv, mul_assoc, ← pow_add, ← pow_succ', ← two_mul, P.expo]
  unfold op
  rw [hxy, mul_assoc (y*x), e, ← inv_pow, commutatorElement_inv]

theorem op_commutator_left (x y z : A) : ⁅P.op x y,z⁆ = ⁅x,z⁆ * ⁅y,z⁆ := by
  have h : Commute (⁅x,y⁆^P.k) z := ((P.cent z x y).pow_right P.k).symm
  rw [op, commutatorElement_mul_left_eq_conj_mul, h.commutator_eq, mul_one,
    mul_inv_cancel, one_mul, commutatorElement_mul_left_eq_conj_mul,
    (P.cent x y z).eq, mul_inv_cancel_right, (P.cent ⁅y,z⁆ x z).eq]

theorem op_commutator_right (x y z : A) : ⁅x,P.op y z⁆ = ⁅x,y⁆ * ⁅x,z⁆ := by
  have h : Commute x (⁅y,z⁆^P.k) := (P.cent x y z).pow_right P.k
  rw [op, commutatorElement_mul_right_eq_mul_conj, h.commutator_eq, mul_one,
    mul_inv_cancel_right, commutatorElement_mul_right_eq_mul_conj,
    (P.cent y x z).right_comm, mul_inv_cancel_right]

theorem op_assoc (x y z : A) : P.op (P.op x y) z = P.op x (P.op y z) := by
  change P.op x y * z * ⁅P.op x y,z⁆^P.k = x * P.op y z * ⁅x,P.op y z⁆^P.k
  rw [op_commutator_left, op_commutator_right,
    (P.cent ⁅x,z⁆ y z).mul_pow, (P.cent ⁅x,y⁆ x z).mul_pow, op, op]
  have h₁ := ((P.cent z x y).pow_right P.k).symm
  have h₂ := (P.cent (⁅x,y⁆^P.k * ⁅x,z⁆^P.k) y z).pow_right P.k
  calc
    _ = x * (y * z * ((⁅x,y⁆^P.k * ⁅x,z⁆^P.k) * ⁅y,z⁆^P.k)) := by
      rw [h₁.right_comm]
      simp only [mul_assoc]
    _ = _ := by rw [h₂.eq]; simp only [mul_assoc]

end ClassTwo

/-- A separate type keeps both the original group law and the new
additive law available on the same elements. -/
@[ext] structure Linear (P : ClassTwo A) where
  val : A

namespace Linear

variable {P : ClassTwo A}

instance : Zero (Linear P) := ⟨⟨1⟩⟩
instance : Add (Linear P) := ⟨fun x y => ⟨P.op x.val y.val⟩⟩
instance : Neg (Linear P) := ⟨fun x => ⟨x.val⁻¹⟩⟩

instance : AddCommGroup (Linear P) where
  add_comm x y := Linear.ext (P.op_comm x.val y.val)
  add_assoc x y z := Linear.ext (P.op_assoc x.val y.val z.val)
  add_zero x := Linear.ext (show P.op x.val 1 = x.val by simp [ClassTwo.op])
  zero_add x := Linear.ext (show P.op 1 x.val = x.val by simp [ClassTwo.op])
  neg_add_cancel x := Linear.ext (show P.op x.val⁻¹ x.val = 1 by
    simp [ClassTwo.op, commutatorElement_inv_left])
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem val_nsmul (v : Linear P) (n : ℕ) : (n • v).val = v.val ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; rfl
  | succ n ih =>
    rw [succ_nsmul]
    change P.op (n • v).val v.val = _
    rw [ih, ClassTwo.op, ((Commute.refl v.val).pow_left n).commutator_eq, one_pow,
      mul_one, pow_succ]

theorem val_sub (v w : Linear P) :
    (v - w).val = v.val * w.val⁻¹ * ⁅v.val,w.val⁻¹⁆^P.k := by
  rw [sub_eq_add_neg]
  rfl

/-- Automorphisms of the original group act additively. -/
def action (P : ClassTwo A) (f : MulAut A) : AddMonoid.End (Linear P) where
  toFun v := ⟨f v.val⟩
  map_zero' := Linear.ext (map_one f)
  map_add' v w := Linear.ext (show f (P.op v.val w.val) = P.op (f v.val) (f w.val) by
    rw [ClassTwo.op, ClassTwo.op, map_mul, map_mul, map_pow, map_commutatorElement])

end Linear

/-- Binomial expansion on an abelian group when the image alone has
exponent dividing p. No condition is placed on the rest of the group. -/
theorem end_pow {V : Type u} [AddCommGroup V] {p : ℕ} (hp : p.Prime)
    (X : AddMonoid.End V) (he : ∀ v : V, p • X v = 0) (r : ℕ) :
    (1 + X) ^ (p ^ r) = 1 + X ^ (p ^ r) := by
  induction r with
  | zero => rw [pow_zero, pow_one, pow_one]
  | succ r ih =>
    rw [pow_succ p r, pow_mul, ih, pow_mul X]
    have hz (v : V) : (X ^ (p ^ r)) (p • v) = 0 := by
      rw [map_nsmul]
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_pos hp.pos r).ne'
      rw [hk, pow_succ']
      exact he _
    have h : (1 + X ^ (p ^ r)) ^ p - 1 = (X ^ (p ^ r)) ^ p := by
      apply AddMonoid.End.ext
      intro v
      obtain ⟨w, _, hw⟩ := Power.binomial_action hp (X ^ (p ^ r)) ⊤ (by simp) v (by simp)
      simpa only [hz, zero_add] using hw
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

variable {G : Type u} [Group G] (D : Subgroup G) [D.Normal] (P : ClassTwo D)

/-- Additive conjugation on the class-two section. -/
def conjugation (x : G) : AddMonoid.End (Linear P) :=
  Linear.action P (MulAut.conjNormal (H := D) x)

def difference (x : G) : AddMonoid.End (Linear P) := conjugation D P x - 1

theorem conjugation_pow (x : G) (n : ℕ) :
    (conjugation D P x) ^ n = conjugation D P (x ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    unfold conjugation
    rw [map_one]
    rfl
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    unfold conjugation
    rw [map_mul]
    rfl

/-- If x^(p^r) is central and the image of its difference operator
has exponent p, the p^r-th iterate is the zero endomorphism. -/
theorem difference_pow {p : ℕ} (hp : p.Prime) (x : G) (r : ℕ)
    (he : ∀ v : Linear P, p • difference D P x v = 0)
    (hx : x ^ (p ^ r) ∈ Subgroup.center G) : difference D P x ^ (p ^ r) = 0 := by
  have h : 1 + difference D P x = conjugation D P x := by unfold difference; abel
  have h1 : 1 + difference D P x ^ (p ^ r) = 1 := by
    rw [← end_pow hp _ he, h, conjugation_pow]
    apply AddMonoid.End.ext
    intro v
    apply Linear.ext
    change MulAut.conjNormal (H := D) (x ^ (p ^ r)) v.val = v.val
    apply Subtype.ext
    rw [MulAut.conjNormal_apply, ← Subgroup.mem_center_iff.mp hx _, mul_inv_cancel_right]
  exact add_left_cancel (h1.trans (add_zero 1).symm)

end Kourovka1489.LongPower
