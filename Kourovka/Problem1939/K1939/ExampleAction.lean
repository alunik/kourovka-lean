import K1939.ExampleBase

/-! The central extension and its action. -/
set_option autoImplicit false
open scoped commutatorElement
namespace K1939.Example

abbrev U := k × k
abbrev V := Multiplicative U
abbrev T := Multiplicative k

/-- The central coordinate is the last copy of U. -/
@[ext] structure E where
  u : U
  t : k
  w : U
  deriving DecidableEq, Fintype

instance : Group E where
  mul x y := ⟨x.u+y.u, x.t+y.t, x.w+y.w+y.t • x.u⟩
  one := ⟨0,0,0⟩
  inv x := ⟨-x.u,-x.t,-x.w+x.t • x.u⟩
  mul_assoc x y z := by
    apply E.ext
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    · change x.w + y.w + y.t • x.u + z.w + z.t • (x.u + y.u) =
        x.w + (y.w + z.w + z.t • y.u) + (y.t + z.t) • x.u
      rw [smul_add,add_smul]; abel
  one_mul x := by
    apply E.ext
    · exact zero_add _
    · exact zero_add _
    · change 0 + x.w + x.t • (0 : U) = x.w
      simp
  mul_one x := by
    apply E.ext
    · exact add_zero _
    · exact add_zero _
    · change x.w + 0 + (0:k) • x.u = x.w
      simp
  inv_mul_cancel x := by
    apply E.ext
    · exact neg_add_cancel _
    · exact neg_add_cancel _
    · change -x.w + x.t • x.u + x.w + x.t • (-x.u) = 0
      rw [smul_neg]; abel

def z (w : U) : E := ⟨0,0,w⟩

theorem central (w : U) (e : E) : Commute e (z w) := by
  change e * z w = z w * e
  apply E.ext
  · change e.u + 0 = 0 + e.u
    simp
  · change e.t + 0 = 0 + e.t
    simp
  · change e.w + w + (0:k) • e.u = w + e.w + e.t • (0:U)
    simp [add_comm]

theorem z_comm (u w v : U) :
    ⁅(⟨u,0,w⟩ : E), (⟨0,1,v⟩ : E)⁆ = z u := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  apply E.ext
  · change u + 0 = 0 + 0 + u
    simp
  · change (0:k) + 1 = 0 + 1 + 0
    simp
  · change w + v + (1:k) • u = u + v + (1:k) • (0:U) + w + (0:k) • ((0:U)+0)
    simp; abel

def weight (i : I) : k := 2 ^ i.val

theorem weight_zero : weight 0 = 1 := by decide
theorem weight_add : ∀ i j : I, weight (i+j) = weight i * weight j := by decide

def spin (d : D) (v : U) : U :=
  if Parity.bit d.j then (weight d.i * v.2, weight (-d.i) * v.1)
  else (weight d.i * v.1, weight (-d.i) * v.2)

theorem spin_one (v : U) : spin 1 v = v := by
  change (weight 0 * v.1, weight (-0) * v.2) = v
  simp [weight_zero]

theorem spin_add (d : D) (u v : U) : spin d (u+v) = spin d u + spin d v := by
  unfold spin; split <;> simp [mul_add]

theorem spin_smul (d : D) (r : k) (v : U) : spin d (r • v) = r • spin d v := by
  unfold spin; split <;> simp [mul_left_comm]

theorem spin_mul (a b : D) (u : U) : spin (a*b) u = spin a (spin b u) := by
  change spin ⟨a.i + sign (Parity.bit a.j) b.i, a.j+b.j⟩ u = _
  simp only [spin, Parity.add]
  cases Parity.bit a.j <;> cases Parity.bit b.j <;>
    simp [sign, weight_add, mul_assoc, mul_left_comm]

def twisted (b : B) (v : U) : U := weight b.j • spin (toD b) v

def transform (b : B) (e : E) : E :=
  ⟨spin (toD b) e.u, weight b.j * e.t, twisted b e.w⟩

theorem twist_identity (w : U) : twisted 1 w = w := by
  change weight 0 • spin (toD 1) w = w
  simp [weight_zero, spin_one]

theorem twist_mul (a b : B) (w : U) :
    twisted (a*b) w = twisted a (twisted b w) := by
  change weight (a.j+b.j) • spin (toD (a*b)) w = _
  rw [weight_add, map_mul, spin_mul, mul_smul]
  simp only [twisted,spin_smul]

theorem transform_one (e : E) : transform 1 e = e := by
  change (⟨spin (toD 1) e.u,weight 0 * e.t,twisted 1 e.w⟩ : E) = _
  simp [spin_one,weight_zero,twist_identity]

theorem transform_mul (a b : B) (e : E) :
    transform (a*b) e = transform a (transform b e) := by
  apply E.ext
  · exact (congrArg (fun d => spin d e.u) (map_mul toD a b)).trans (spin_mul _ _ _)
  · change weight (a.j+b.j) * e.t = weight a.j * (weight b.j * e.t)
    rw [weight_add,mul_assoc]
  · exact twist_mul _ _ _

theorem transform_product (a : B) (x y : E) :
    transform a (x*y) = transform a x * transform a y := by
  apply E.ext
  · exact spin_add _ _ _
  · exact mul_add _ _ _
  · change weight a.j • spin (toD a) (x.w + y.w + y.t • x.u) =
      weight a.j • spin (toD a) x.w + weight a.j • spin (toD a) y.w +
        (weight a.j * y.t) • spin (toD a) x.u
    simp only [spin_add,spin_smul,smul_add,mul_smul]

/-- Package a multiplicative action with inverse supplied by the group. -/
def auts {G N : Type} [Group G] [Group N] (f : G → N → N)
    (e : ∀ x, f 1 x = x) (m : ∀ a b x, f (a*b) x = f a (f b x))
    (h : ∀ a x y, f a (x*y) = f a x * f a y) : G →* MulAut N where
  toFun a := {
    toFun := f a
    invFun := f a⁻¹
    left_inv := fun x => by rw [← m, inv_mul_cancel, e]
    right_inv := fun x => by rw [← m, mul_inv_cancel, e]
    map_mul' := h a }
  map_one' := MulEquiv.ext e
  map_mul' a b := MulEquiv.ext (m a b)

def act : B →* MulAut E := auts transform transform_one transform_mul transform_product

def actV : D →* MulAut V :=
  auts (fun d v => Multiplicative.ofAdd (spin d v.toAdd))
    (fun v => congrArg Multiplicative.ofAdd (spin_one v.toAdd))
    (fun a b v => congrArg Multiplicative.ofAdd (spin_mul a b v.toAdd))
    (fun d v w => congrArg Multiplicative.ofAdd (spin_add d v.toAdd w.toAdd))

def actT : C →* MulAut T :=
  auts (fun c t => Multiplicative.ofAdd (weight c.toAdd * t.toAdd))
    (fun t => congrArg Multiplicative.ofAdd (show weight 0 * t.toAdd = t.toAdd by
      rw [weight_zero, one_mul]))
    (fun a b t => congrArg Multiplicative.ofAdd
      (show weight (a.toAdd+b.toAdd) * t.toAdd =
        weight a.toAdd * (weight b.toAdd * t.toAdd) by rw [weight_add,mul_assoc]))
    (fun c t s => congrArg Multiplicative.ofAdd (mul_add (weight c.toAdd) t.toAdd s.toAdd))

end K1939.Example
