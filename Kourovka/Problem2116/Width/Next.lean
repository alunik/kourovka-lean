import Width.Tree

noncomputable section
namespace Width

open scoped Classical

/-- The digit at level `i` moves exactly when the highest nonidentity
digit occurs at level `i+1`. -/
private def factor (t : (ℕ × H) → H) (x : X) (i : ℕ) : H :=
  if Low (i + 1) x ∧ x.1 (i + 1) ≠ 1 then t (i, x.1 (i + 1)) else 1

private theorem factor_low (t : (ℕ × H) → H) (x : X) (i : ℕ) (hx : Low i x) :
    factor t x i = 1 := by
  simp [factor, hx (i + 1) (Nat.lt_succ_self i)]

private theorem factor_agree (t : (ℕ × H) → H) {x y : X} {i : ℕ}
    (hxy : Agree i x y) : factor t x i = factor t y i := by
  have h : Low (i + 1) x ↔ Low (i + 1) y := by
    constructor
    · intro hx j hj
      exact (hxy j (Nat.lt_trans (Nat.lt_succ_self i) hj)).symm.trans (hx j hj)
    · intro hy j hj
      exact (hxy j (Nat.lt_trans (Nat.lt_succ_self i) hj)).trans (hy j hj)
  simp only [factor, h, hxy (i + 1) (Nat.lt_succ_self i)]

private def update (t : (ℕ × H) → H) (x : X) : X :=
  ⟨fun i => factor t x i * x.1 i, by
    obtain ⟨n, hn⟩ := x.property
    refine ⟨n, fun i hi => ?_⟩
    have hx : Low i x := fun j hj => hn j (Nat.lt_trans hi hj)
    change factor t x i * x.1 i = 1
    rw [factor_low t x i hx, one_mul, hn i hi]⟩

private theorem update_low (t : (ℕ × H) → H) (x : X) (i : ℕ) (hx : Low i x) :
    (update t x).1 i = x.1 i := by
  change factor t x i * x.1 i = x.1 i
  rw [factor_low t x i hx, one_mul]

/-- A move cannot change the position or value of the highest nonidentity digit. -/
private theorem update_low_iff (t : (ℕ × H) → H) (x : X) (n : ℕ) :
    Low n (update t x) ↔ Low n x := by
  constructor
  · intro hu i hi
    have hnot : ¬(Low (i + 1) x ∧ x.1 (i + 1) ≠ 1) := by
      rintro ⟨hl, hne⟩
      exact hne ((update_low t x (i + 1) hl).symm.trans
        (hu (i + 1) (Nat.lt_trans hi (Nat.lt_succ_self i))))
    have h : factor t x i * x.1 i = 1 := hu i hi
    simpa only [factor, ite_eq_right hnot, one_mul] using h
  · intro hx i hi
    exact (update_low t x i (fun j hj => hx j (Nat.lt_trans hi hj))).trans (hx i hi)

private theorem factor_update (t u : (ℕ × H) → H) (x : X) (i : ℕ) :
    factor t (update u x) i = factor t x i := by
  by_cases hx : Low (i + 1) x
  · simp only [factor, update_low_iff, update_low u x (i + 1) hx]
  · simp [factor, update_low_iff, hx]

private theorem update_one (x : X) : update 1 x = x := by
  apply Subtype.ext
  funext i
  simp [update, factor]

private theorem update_mul (t u : (ℕ × H) → H) (x : X) :
    update (t * u) x = update t (update u x) := by
  apply Subtype.ext
  funext i
  change factor (t * u) x i * x.1 i = factor t (update u x) i * (factor u x i * x.1 i)
  rw [factor_update]
  by_cases h : Low (i + 1) x ∧ x.1 (i + 1) ≠ 1 <;> simp [factor, h, mul_assoc]

private def updatePerm (t : (ℕ × H) → H) : Equiv.Perm X where
  toFun := update t
  invFun := update t⁻¹
  left_inv x := by rw [← update_mul, inv_mul_cancel, update_one]
  right_inv x := by rw [← update_mul, mul_inv_cancel, update_one]

private theorem pres_update (t : (ℕ × H) → H) : Pres (updatePerm t) := by
  intro n x y hxy
  constructor
  · intro i hi
    have h : Agree i x y := fun j hj => hxy j (Nat.lt_trans hi hj)
    change factor t x i * x.1 i = factor t y i * y.1 i
    rw [factor_agree t h, hxy i hi]
  · change (factor t x n * x.1 n)⁻¹ * (factor t y n * y.1 n) = _
    rw [factor_agree t hxy, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

private def updateB (t : (ℕ × H) → H) : B :=
  ⟨⟨updatePerm t, pres_update t, pres_update t⁻¹⟩, by
    change update t o = o
    apply Subtype.ext
    funext i
    exact update_low t o i (fun _ _ => rfl)⟩

/-- Independent left translations on the next digits of the shells. -/
def nextHom : ((ℕ × H) → H) →* B where
  toFun := updateB
  map_one' := Subtype.ext (Subtype.ext (Equiv.ext update_one))
  map_mul' t u := Subtype.ext (Subtype.ext (Equiv.ext (update_mul t u)))

theorem next_apply (t : (ℕ × H) → H) (n : ℕ) (x : X) (hx : Low (n + 1) x)
    (htop : x.1 (n + 1) ≠ 1) :
    ((nextHom t).val.val x).1 n = t (n, x.1 (n + 1)) * x.1 n := by
  change factor t x n * x.1 n = _
  rw [factor, ite_eq_left ⟨hx, htop⟩]

end Width
