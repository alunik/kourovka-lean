import Mathlib

noncomputable section
namespace K49
abbrev V := ℤ × ℤ
abbrev L := AddAut V
instance instLGroup : Group L where
  mul g h := AddEquiv.trans h g
  one := AddEquiv.refl _
  inv := AddEquiv.symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel := AddEquiv.self_trans_symm

@[simp] theorem mul_apply (A B : L) (x : V) : (A*B) x = A (B x) := rfl
@[simp] theorem one_apply (x : V) : (1 : L) x = x := rfl
@[simp] theorem inv_apply (A : L) (x : V) : A⁻¹ x = A.symm x := rfl

abbrev E := ℚ × ℚ × ℚ × ℚ
def e : E := (1,0,0,0)
def p : V := (1,0)
def q : V := (0,1)
def D (v w : V) : ℤ := v.1*w.2-v.2*w.1
def det (A : L) : ℤ := D (A p) (A q)
def rho (A : L) (b : Bool) (x : E) : E :=
  let a : ℚ := (A p).1
  let c : ℚ := (A p).2
  let r : ℚ := (A q).1
  let d : ℚ := (A q).2
  let s : ℚ := if b then -1 else 1
  let h := x.2.1
  let u := x.2.2.1
  let v := x.2.2.2
  ((det A : ℚ)*x.1, s*((a*d+r*c)*h+r*d*v-a*c*u),
    s*(a*a*u-r*r*v-2*a*r*h), s*(d*d*v-c*c*u+2*c*d*h))

def Den (m : ℕ) (x : E) : Prop := ∃ a b c d : ℤ, m • x = ((a : ℚ),(b : ℚ),(c : ℚ),(d : ℚ))
structure Data (G : Type) [Group G] (k : ℕ) where
  pos : 0 < k
  lin : G → L
  neg : G → Bool
  lin_mul : ∀ x y, lin (x*y) = lin x * lin y
  neg_mul : ∀ x y, neg (x*y) = xor (neg x) (neg y)
  onto : ∀ A : L, ∃ g, lin g = A ∧ neg g = false
  N : G → Prop
  n_iff : ∀ x, N x ↔ lin x = 1 ∧ neg x = false
  v : G → V
  v_mul : ∀ {x y}, N x → N y → v (x*y) = v x + v y
  v_onto : ∀ u : V, ∃ x, N x ∧ v x = u
  v_conj : ∀ g {x}, N x → v (g*x*g⁻¹) = lin g (v x)
  C : G → Prop
  c_iff : ∀ x, C x ↔ N x ∧ v x = 0
  z : G → E
  z_mul : ∀ {x y}, C x → C y → z (x*y) = z x + z y
  z_inj : ∀ {x y}, C x → C y → z x = z y → x = y
  z_conj : ∀ g {x}, C x → z (g*x*g⁻¹) = rho (lin g) (neg g) (z x)
  span : ∀ u : E, ∃ (m : ℕ) (x : G), 0 < m ∧ C x ∧ z x = m • u
  bound : ∃ m : ℕ, 0 < m ∧ ∀ x, C x → Den m (z x)
  axis : ∀ t : ℚ, (∃ x, C x ∧ z x = t • e) ↔ ∃ a : ℤ, t = a
  comm : ∀ {x y}, N x → N y → z (x*y*x⁻¹*y⁻¹) = ((k : ℚ) * (D (v x) (v y) : ℚ)) • e
end K49

