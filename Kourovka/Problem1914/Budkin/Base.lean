import Budkin.Types

namespace Budkin

/-- A faithful diagonal character of the additive group of order five. -/
def α (a : F) : E := (3 : E) ^ a.val

@[simp] theorem alpha_zero : α 0 = 1 := by decide
@[simp] theorem alpha_one : α 1 = 3 := by decide
theorem alpha_add : ∀ a b : F, α (a + b) = α a * α b := by decide
theorem alpha_inj : Function.Injective α := by
  have h : ∀ a b : F, α a = α b → a = b := by decide
  exact fun {_ _} => h _ _

/-- Use a common shift in the two factors in the paper. -/
@[ext] structure G where
  v : C → E
  u : C → F
  h : C → H
  t : C
  deriving Fintype

instance : One G where
  one := ⟨0,0,1,0⟩
instance : Mul G where
  mul a b := ⟨fun c => a.v c + α (a.u c) * b.v (c-a.t),
    fun c => a.u c + b.u (c-a.t), fun c => a.h c * b.h (c-a.t), a.t + b.t⟩
instance : Inv G where
  inv a := ⟨fun c => -(α (-a.u (c+a.t)) * a.v (c+a.t)),
    fun c => -a.u (c+a.t), fun c => (a.h (c+a.t))⁻¹, -a.t⟩

@[simp] theorem G.mul_t (a b : G) : (a*b).t = a.t + b.t := rfl
@[simp] theorem G.mul_u (a b : G) (i : C) : (a*b).u i = a.u i + b.u (i-a.t) := rfl
@[simp] theorem G.mul_v (a b : G) (i : C) :
    (a*b).v i = a.v i + α (a.u i) * b.v (i-a.t) := rfl
@[simp] theorem G.mul_h (a b : G) (i : C) : (a*b).h i = a.h i * b.h (i-a.t) := rfl
@[simp] theorem G.one_t : (1 : G).t = 0 := rfl
@[simp] theorem G.one_v : (1 : G).v = 0 := rfl
@[simp] theorem G.one_u : (1 : G).u = 0 := rfl
@[simp] theorem G.one_h : (1 : G).h = 1 := rfl

instance : Group G where
  mul_assoc a b d := by
    apply G.ext
    · funext i; simp [alpha_add, sub_add_eq_sub_sub, mul_add, add_assoc, mul_assoc]
    · funext i; simp [sub_add_eq_sub_sub, add_assoc]
    · funext i; simp [sub_add_eq_sub_sub, mul_assoc]
    · exact add_assoc _ _ _
  one_mul a := by apply G.ext <;> simp [funext_iff]
  mul_one a := by apply G.ext <;> simp [funext_iff]
  inv_mul_cancel a := by
    change G.mk (fun c => -(α (-a.u (c+a.t)) * a.v (c+a.t))) (fun c => -a.u (c+a.t)) (fun c => (a.h (c+a.t))⁻¹) (-a.t) * a = 1
    apply G.ext <;> simp [funext_iff]

end Budkin
