import K345.Defs

namespace K345
open Matrix
variable {n : ℕ} {x y : MU n}

theorem upper_mul (hx : Upper x) (hy : Upper y) : Upper (x * y) := by
  intro i j hj
  rw [Units.val_mul, show x.val * y.val - 1 =
    (x.val-1)*(y.val-1) + (x.val-1) + (y.val-1) by noncomm_ring]
  rw [Matrix.add_apply, Matrix.add_apply, hx i j hj, hy i j hj, add_zero, add_zero, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rcases le_total k i with h | h
  · rw [hx i k h, zero_mul]
  · rw [hy k j (hj.trans h), mul_zero]

def ut (n : ℕ) : Subgroup (MU n) where
  carrier := {x | Upper x ∧ Upper x⁻¹}
  one_mem' := by simp [Upper, Strict]
  mul_mem' := fun {x y} hx hy => ⟨upper_mul hx.1 hy.1, by
    rw [_root_.mul_inv_rev]; exact upper_mul hy.2 hx.2⟩
  inv_mem' := fun {x} hx => ⟨hx.2, by rw [inv_inv]; exact hx.1⟩

theorem ut_upper (hx : x ∈ ut n) : Upper x := hx.1

def EvenEntries (A : Mat n) : Prop := ∀ i j, (2:ℤ) ∣ A i j

theorem even_mul_right {A : Mat n} (hA : EvenEntries A) (B : Mat n) :
    EvenEntries (A*B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (hA _ _) _

theorem even_mul_left (B : Mat n) {A : Mat n} (hA : EvenEntries A) :
    EvenEntries (B*A) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (hA _ _) _

def ev (n : ℕ) : Subgroup (MU n) where
  carrier := {x | x ∈ ut n ∧ EvenM x}
  one_mem' := ⟨(ut n).one_mem, by simp [EvenM]⟩
  mul_mem' := fun {x y} hx hy => ⟨(ut n).mul_mem hx.1 hy.1, by
    intro i j
    rw [Units.val_mul, show x.val*y.val-1 = (x.val-1)*y.val+(y.val-1) by noncomm_ring,
      Matrix.add_apply]
    exact dvd_add (even_mul_right hx.2 y.val i j) (hy.2 i j)⟩
  inv_mem' := fun {x} hx => ⟨(ut n).inv_mem hx.1, by
    intro i j
    have he : (x⁻¹).val - 1 = -((x.val-1)*(x⁻¹).val) := by
      rw [sub_mul, one_mul, Units.mul_inv, neg_sub]
    rw [he, Matrix.neg_apply]
    exact dvd_neg.mpr (even_mul_right hx.2 (x⁻¹).val i j)⟩

theorem ev_le_ut (n : ℕ) : ev n ≤ ut n := fun _ hx => hx.1
theorem ev_even (hx : x ∈ ev n) : EvenM x := hx.2
theorem ev_mem_iff : x ∈ ev n ↔ x ∈ ut n ∧ EvenM x := Iff.rfl

theorem ev_conj (hx : x ∈ ut n) (hy : y ∈ ev n) : x*y*x⁻¹ ∈ ev n := by
  refine ⟨(ut n).mul_mem ((ut n).mul_mem hx hy.1) ((ut n).inv_mem hx), ?_⟩
  intro i j
  rw [Units.val_mul, Units.val_mul, show x.val*y.val*(x⁻¹).val-1 =
    x.val*(y.val-1)*(x⁻¹).val by rw [mul_sub, mul_one, sub_mul, Units.mul_inv]]
  exact even_mul_right (even_mul_left x.val hy.2) _ i j

theorem strict_single {i j : Fin n} (h : i<j) (z : ℤ) : Strict (single i j z) := by
  intro a b hab
  apply single_apply_of_ne
  rintro ⟨rfl,rfl⟩
  exact h.not_ge hab

theorem ut_T {i j : Fin n} (h : i<j) (z : ℤ) : HasT (ut n) i j z := by
  let A := single i j z
  have hA : A*A=0 := single_mul_single_of_ne _ _ _ _ h.ne' _
  let u : MU n := ⟨1+A,1-A,by rw [mul_sub,mul_one,add_mul,one_mul,hA]; abel,
    by rw [sub_mul,one_mul,mul_add,mul_one,hA]; abel⟩
  refine ⟨u, ⟨?_, ?_⟩, rfl⟩
  · change Strict (1+A-1)
    rw [add_sub_cancel_left]
    exact strict_single h z
  · change Strict (1-A-1)
    rw [sub_right_comm,sub_self,zero_sub]
    intro a b hab
    rw [Matrix.neg_apply, show A a b = 0 from strict_single h z a b hab, neg_zero]

theorem ev_T {i j : Fin n} (h : i<j) (z : ℤ) (hz : (2:ℤ) ∣ z) :
    HasT (ev n) i j z := by
  obtain ⟨x,hx,he⟩ := ut_T h z
  refine ⟨x, ⟨hx, ?_⟩, he⟩
  intro a b
  rw [he, add_sub_cancel_left]
  by_cases h' : i=a ∧ j=b
  · rcases h' with ⟨rfl,rfl⟩
    simpa using hz
  · rw [single_apply_of_ne _ _ _ _ _ h']
    exact dvd_zero _
end K345
