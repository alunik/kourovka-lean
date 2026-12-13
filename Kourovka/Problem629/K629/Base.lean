import Mathlib

set_option autoImplicit false
noncomputable section
namespace K629
abbrev F := ZMod 7
abbrev V := F × F
def e1 : V := (1,0)
def e2 : V := (0,1)
def ω (x y : V) : F := x.1 * y.2 - x.2 * y.1
instance vEquivGroup : Group (V ≃+ V) where
  one := AddEquiv.refl V
  mul f g := g.trans f
  inv f := f.symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel f := AddEquiv.ext (fun x => f.symm_apply_apply x)
@[simp] theorem v_one (v : V) : (1 : V ≃+ V) v = v := rfl
@[simp] theorem v_mul (a b : V ≃+ V) (v : V) : (a*b) v = a (b v) := rfl

def lin : Subgroup (V ≃+ V) where
  carrier := {g | (∀ x y, ω (g x) (g y) = ω x y) ∨ (∀ x y, ω (g x) (g y) = -ω x y)}
  one_mem' := Or.inl (fun _ _ => rfl)
  mul_mem' := by
    rintro a b (ha|ha) (hb|hb)
    · exact Or.inl fun x y => (ha (b x) (b y)).trans (hb x y)
    · exact Or.inr fun x y => (ha (b x) (b y)).trans (hb x y)
    · exact Or.inr fun x y => (ha (b x) (b y)).trans (congrArg Neg.neg (hb x y))
    · exact Or.inl fun x y => (ha (b x) (b y)).trans (by rw [hb,neg_neg])
  inv_mem' := by
    rintro a (ha|ha)
    · left; intro x y; change ω (a.symm x) (a.symm y) = ω x y; simpa using (ha (a.symm x) (a.symm y)).symm
    · right; intro x y; change ω (a.symm x) (a.symm y) = -ω x y; simpa using congrArg Neg.neg (ha (a.symm x) (a.symm y)).symm
abbrev B := ↥lin
@[ext] structure A where
  v : V
  b : B
instance : Group A where
  one := ⟨0,1⟩
  mul x y := ⟨x.v + x.b.val y.v, x.b * y.b⟩
  inv x := ⟨-(x.b.val.symm x.v), x.b⁻¹⟩
  mul_assoc x y z := by
    apply A.ext
    · exact show x.v + x.b.val y.v + x.b.val (y.b.val z.v) = x.v + x.b.val (y.v + y.b.val z.v) by rw [map_add,add_assoc]
    · exact mul_assoc _ _ _
  one_mul x := A.ext (zero_add _) (one_mul _)
  mul_one x := A.ext (show x.v + x.b.val 0 = x.v by simp) (mul_one _)
  inv_mul_cancel x := A.ext (neg_add_cancel (x.b.val.symm x.v)) (inv_mul_cancel _)

def tr (v : V) : A := ⟨v,1⟩
def linA (b : B) : A := ⟨0,b⟩

@[simp] theorem A.mul_v (a b : A) : (a*b).v = a.v + a.b.val b.v := rfl
@[simp] theorem A.mul_b (a b : A) : (a*b).b = a.b*b.b := rfl
@[simp] theorem A.one_v : (1:A).v = 0 := rfl
@[simp] theorem A.one_b : (1:A).b = 1 := rfl
@[simp] theorem tr_v (v : V) : (tr v).v = v := rfl
@[simp] theorem tr_b (v : V) : (tr v).b = 1 := rfl
@[simp] theorem linA_v (b : B) : (linA b).v = 0 := rfl
@[simp] theorem linA_b (b : B) : (linA b).b = b := rfl
@[simp] theorem tr_zero : tr 0 = 1 := rfl
theorem tr_add (x y : V) : tr (x+y) = tr x * tr y := A.ext rfl (one_mul _).symm
theorem tr_inj : Function.Injective tr := fun _ _ h => congrArg A.v h
theorem conj_tr (a : A) (v : V) : a * tr v * a⁻¹ = tr (a.b.val v) := by
  rw [mul_inv_eq_iff_eq_mul]
  exact A.ext (add_comm _ _) (by simp)
def negB : B := ⟨AddEquiv.neg V, Or.inl (by intro x y; simp [ω])⟩
@[simp] theorem negB_apply (x : V) : negB.val x = -x := rfl
universe u
variable {H : Type u} [Group H]
def piH (f : MulAut H ≃* A) : H →* A := f.toMonoidHom.comp (MulAut.conj : H →* MulAut H)
def compD (p : H →* A) : Subgroup H where
  carrier := {h | (p h).v = 0}
  one_mem' := by simp
  mul_mem' := by intro x y hx hy; change (p x).v = 0 at hx; change (p y).v = 0 at hy; simp [hx,hy]
  inv_mem' := by
    intro x hx
    change (p x).v = 0 at hx
    rw [Set.mem_ofPred_eq,map_inv]
    change -(p x).b.val.symm (p x).v = 0
    simp [hx]
end K629
