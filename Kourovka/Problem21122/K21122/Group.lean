import K21122.Data

/-! The group laws for a finite block. -/
set_option autoImplicit false

namespace K21122

namespace GroupAux

variable {n : ℕ}

theorem bit_cases : ∀ b : B, b = 0 ∨ b = 1 := by decide

theorem bit_self : ∀ b : B, b + b = 0 := by decide

theorem bit_cancel : ∀ a b : B, a + b + b = a := by decide

theorem bit_cancel_left : ∀ a b : B, a + (a + b) = b := by decide

theorem bit_inv : ∀ a b : B, a + b + a + b = 0 := by decide

theorem tr_id (a : V n) : tr 0 a = a := by
  funext u
  simp [tr]

theorem tr_zero (s : S n) : tr s 0 = 0 := rfl

theorem tr_sum (s : S n) (a b : V n) : tr s (a + b) = tr s a + tr s b := rfl

theorem tr_comp (s t : S n) (a : V n) : tr s (tr t a) = tr (s + t) a := by
  funext u
  simp only [tr, add_assoc]

theorem dot_left (a b c : V n) : dot (a + b) c = dot a c + dot b c := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dot_right (a b c : V n) : dot a (b + c) = dot a b + dot a c := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dot_symm (a b : V n) : dot a b = dot b a := by
  simp only [dot, mul_comm]

theorem dot_tr (s : S n) (a b : V n) : dot (tr s a) (tr s b) = dot a b :=
  Equiv.sum_comp (Equiv.addRight s) (fun u => a u * b u)

theorem dot_tr_comp (s t : S n) (a b : V n) :
    dot (tr s a) (tr (s + t) b) = dot a (tr t b) := by
  rw [← tr_comp, dot_tr]

/-- Reordering the two vector coordinates contributes the quadratic term. -/
theorem swap_sum (c d : B) (u v a b : V n) :
    c + d + dot u b + dot (u + a) (v + b) =
      c + (d + dot a b) + dot u v + dot v a := by
  rw [dot_left, dot_right, dot_right, dot_symm a v]
  calc
    _ = (dot u b + dot u b) + (c + (d + dot a b) + dot u v + dot v a) := by ac_rfl
    _ = _ := by rw [bit_self, zero_add]

set_option maxHeartbeats 800000 in
theorem assoc (x y z : E n) : op (op x y) z = op x (op y z) := by
  rcases bit_cases x.bit with hx | hx <;> rcases bit_cases y.bit with hy | hy <;>
    apply E.ext <;>
    simp only [op, hx, hy, bit_self, bit_cancel_left, add_zero, zero_add, one_ne_zero, ↓reduceIte,
      swap_sum, tr_sum, tr_comp] <;>
    (try simp only [dot_left, dot_right, dot_tr_comp, dot_tr, dot_symm z.b z.a, bit_cancel]) <;>
    simp only [add_assoc, add_comm, add_left_comm]

theorem left_unit (x : E n) : op (unitE n) x = x := by
  apply E.ext <;> simp [op, unitE, tr_id, dot]

theorem right_unit (x : E n) : op x (unitE n) = x := by
  apply E.ext <;> simp [op, unitE, tr_zero, dot]

def inverse (x : E n) : E n :=
  let a := tr x.s (if x.bit = 0 then x.a else x.b)
  let b := tr x.s (if x.bit = 0 then x.b else x.a)
  let c := if x.bit = 0 then x.c else x.c + dot x.a x.b
  ⟨a, b, c + dot a b, x.s, x.bit⟩

theorem inv_mul (x : E n) : op (inverse x) x = unitE n := by
  apply E.ext
  · funext u
    exact bit_self _
  · funext u
    exact bit_self _
  · exact bit_inv _ _
  · funext i
    exact bit_self _
  · exact bit_self _

end GroupAux

instance {n : ℕ} : Group (E n) where
  mul := op
  one := unitE n
  inv := GroupAux.inverse
  mul_assoc := GroupAux.assoc
  one_mul := GroupAux.left_unit
  mul_one := GroupAux.right_unit
  inv_mul_cancel := GroupAux.inv_mul

end K21122
