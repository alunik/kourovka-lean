import K345.Defs

namespace K345
open Matrix
open scoped commutatorElement

variable {n : ℕ} {S V : Subgroup (MU n)} {i j b : Fin n} {A B : ℤ}

/-- The commutator of two increments when the second kills both on the left. -/
theorem mat_comm_of_mul_zero {x y : MU n} {X Y : Mat n}
    (hx : x.val = 1 + X) (hy : y.val = 1 + Y) (hyx : Y * X = 0) (hyy : Y * Y = 0) :
    (⁅x, y⁆).val = 1 + X * Y := by
  have h : (1 + X*Y) * y.val * x.val = x.val * y.val := by
    rw [hx, hy]
    simp only [add_mul, mul_add, mul_one, one_mul, mul_assoc, hyx, hyy, mul_zero, add_zero]
    abel
  rw [commutatorElement_def, Units.val_mul, Units.val_mul, Units.val_mul, ← h,
    mul_assoc (_ * y.val) x.val (x⁻¹).val, Units.mul_inv, mul_one, mul_assoc,
    Units.mul_inv, mul_one]

theorem hasT_zero (S : Subgroup (MU n)) (i j : Fin n) : HasT S i j 0 :=
  ⟨1, S.one_mem, by simp⟩

theorem HasT.add (hA : HasT S i j A) (hB : HasT S i j B) (hij : i < j) :
    HasT S i j (A + B) := by
  obtain ⟨x,hx,hx'⟩ := hA
  obtain ⟨y,hy,hy'⟩ := hB
  refine ⟨x*y, S.mul_mem hx hy, ?_⟩
  rw [Units.val_mul, hx', hy', single_add, add_mul, one_mul, mul_add, mul_one,
    single_mul_single_of_ne _ _ _ _ hij.ne' _]
  abel

theorem HasT.neg (hA : HasT S i j A) (hij : i < j) : HasT S i j (-A) := by
  obtain ⟨x,hx,hx'⟩ := hA
  have he : x.val * (1 + single i j (-A)) = 1 := by
    rw [hx', add_mul, one_mul, mul_add, mul_one,
      single_mul_single_of_ne _ _ _ _ hij.ne' _, ← single_neg]
    abel
  refine ⟨x⁻¹, S.inv_mem hx, ?_⟩
  calc
    (x⁻¹).val = (x⁻¹).val * 1 := (mul_one _).symm
    _ = (x⁻¹).val * (x.val * (1 + single i j (-A))) := by rw [he]
    _ = 1 + single i j (-A) := by rw [← mul_assoc, Units.inv_mul, one_mul]

theorem HasT.int_mul (hA : HasT S i j A) (hij : i < j) (z : ℤ) :
    HasT S i j (z*A) := by
  induction z using Int.induction_on with
  | zero => rw [zero_mul]; exact hasT_zero _ _ _
  | succ k ih => rw [add_mul, one_mul]; exact ih.add hA hij
  | pred k ih => rw [sub_mul, one_mul, sub_eq_add_neg]; exact ih.add (hA.neg hij) hij

theorem HasT.mul_comm (hA : HasT S i j A) (hB : HasT V j b B)
    (hij : i < j) (hjb : j < b) : HasT ⁅S,V⁆ i b (A*B) := by
  obtain ⟨x,hx,hx'⟩ := hA
  obtain ⟨y,hy,hy'⟩ := hB
  refine ⟨⁅x,y⁆, Subgroup.commutator_mem_commutator hx hy, ?_⟩
  rw [mat_comm_of_mul_zero hx' hy'
    (single_mul_single_of_ne _ _ _ _ (hij.trans hjb).ne' _)
    (single_mul_single_of_ne _ _ _ _ hjb.ne' _), single_mul_single_same]

theorem HasT.mul (hA : HasT S i j A) (hB : HasT S j b B)
    (hij : i < j) (hjb : j < b) : HasT S i b (A*B) := by
  obtain ⟨x,hx,he⟩ := hA.mul_comm hB hij hjb
  exact ⟨x, S.commutator_le_self hx, he⟩

end K345
