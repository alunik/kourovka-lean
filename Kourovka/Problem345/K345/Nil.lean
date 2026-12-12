import K345.Basic

namespace K345
open scoped commutatorElement

namespace UTNil
variable {n r s : ℕ}

/-- Entries below superdiagonal `r` vanish. -/
private def Depth (r : ℕ) (A : Mat n) : Prop :=
  ∀ i j : Fin n, j.val < i.val + r → A i j = 0

private theorem depth_mul {A B : Mat n} (hA : Depth r A) (hB : Depth s B) :
    Depth (r + s) (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k.val < i.val + r
  · rw [hA i k hk, zero_mul]
  · rw [hB k j (by omega), mul_zero]

private theorem depth_one {x : MU n} (hx : x ∈ ut n) : Depth 1 (x.val - 1) := by
  intro i j hij
  exact ut_upper hx i j (by omega)

private theorem depth_zero {x : MU n} (hx : x ∈ ut n) : Depth 0 x.val := by
  intro i j hij
  have h := ut_upper hx i j (by omega)
  rw [Matrix.sub_apply, Matrix.one_apply_ne (show i ≠ j by omega), sub_zero] at h
  exact h

private def layer (n r : ℕ) : Subgroup (MU n) where
  carrier := {x | x ∈ ut n ∧ Depth r (x.val - 1)}
  one_mem' := by
    refine ⟨(ut n).one_mem, ?_⟩
    intro i j _
    rw [Units.val_one, sub_self, Matrix.zero_apply]
  mul_mem' := by
    rintro x y ⟨hx, hX⟩ ⟨hy, hY⟩
    refine ⟨(ut n).mul_mem hx hy, ?_⟩
    have he : (x * y).val - 1 = (x.val - 1) * y.val + (y.val - 1) := by
      rw [Units.val_mul, sub_mul, one_mul, sub_add_sub_cancel]
    rw [he]
    intro i j hij
    rw [Matrix.add_apply, depth_mul hX (depth_zero hy) i j hij, hY i j hij, add_zero]
  inv_mem' := by
    rintro x ⟨hx, hX⟩
    have hi := (ut n).inv_mem hx
    refine ⟨hi, ?_⟩
    have he : (x⁻¹).val - 1 = -((x.val - 1) * (x⁻¹).val) := by
      rw [sub_mul, Units.mul_inv, one_mul, neg_sub]
    rw [he]
    intro i j hij
    rw [Matrix.neg_apply, depth_mul hX (depth_zero hi) i j hij, neg_zero]

private theorem comm_diff (x y : MU n) :
    (⁅x, y⁆).val - 1 =
    ((x.val - 1) * (y.val - 1) - (y.val - 1) * (x.val - 1)) * (x⁻¹ * y⁻¹).val := by
  have h : (x.val - 1) * (y.val - 1) - (y.val - 1) * (x.val - 1) =
      x.val * y.val - y.val * x.val := by
    simp only [sub_mul, mul_sub, one_mul, mul_one]
    abel
  rw [h, sub_mul]
  simp only [commutatorElement_def, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left,
    Units.mul_inv]

private theorem lower_le_layer (n r : ℕ) :
    (ut n).lowerCentralSeries r ≤ layer n (r + 1) := by
  induction r with
  | zero =>
    intro x hx
    exact ⟨hx, depth_one hx⟩
  | succ r ih =>
    rw [Subgroup.lowerCentralSeries_succ]
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    obtain ⟨hu, hX⟩ := ih hx
    have hY := depth_one hy
    have hd : Depth (r + 1 + 1)
        ((x.val - 1) * (y.val - 1) - (y.val - 1) * (x.val - 1)) := by
      intro i j hij
      rw [Matrix.sub_apply, depth_mul hX hY i j hij, depth_mul hY hX i j (by omega), sub_self]
    refine ⟨?_, ?_⟩
    · rw [commutatorElement_def]
      exact (ut n).mul_mem ((ut n).mul_mem ((ut n).mul_mem hu hy)
        ((ut n).inv_mem hu)) ((ut n).inv_mem hy)
    · rw [comm_diff]
      exact depth_mul (r := r + 1 + 1) (s := 0) hd
        (depth_zero ((ut n).mul_mem ((ut n).inv_mem hu) ((ut n).inv_mem hy)))

end UTNil

/-- The integral unitriangular group at each finite stage is nilpotent. -/
theorem ut_nilpotent (n : ℕ) : Group.IsNilpotent (ut n) := by
  apply (Subgroup.isNilpotent_iff_lowerCentralSeries (ut n)).mpr
  refine ⟨n, eq_bot_iff.mpr ?_⟩
  intro x hx
  have hd := (UTNil.lower_le_layer n n hx).2
  apply Subgroup.mem_bot.mpr
  apply Units.val_eq_one.mp
  apply sub_eq_zero.mp
  apply Matrix.ext
  intro i j
  rw [Matrix.zero_apply]
  exact hd i j (by omega)

end K345
