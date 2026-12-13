import K126.Action

/-! Normalized fixed vectors for the moving words. -/

set_option autoImplicit false
noncomputable section
namespace K126

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem seventh_scalar : ∀ x : k, x ^ 7 = x := by decide

private theorem scale_product (c : k) (v : V) :
    (∏ j : k, c * v j) = c * ∏ j, v j := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ZMod.card, seventh_scalar]

private theorem product_invariant (u : F) (v : V) :
    (∏ j : k, concrete.ρ u v j) = ∏ j, v j := by
  obtain ⟨f, _, hp, hf⟩ := Monomial.form u
  change (∏ j : k, Monomial.ρ u v j) = _
  simp_rw [hf]
  rw [Finset.prod_mul_distrib, hp, one_mul]
  exact Finset.prod_equiv (Equiv.subRight (Monomial.shift u)) (by simp) (by intros; rfl)

private def initialVec (w : F) : V := (concrete.fixed w).choose

/-- Divide by the coordinate product. Scaling by a scalar changes the product
by its seventh power, equal to the scalar itself. -/
def vec (w : F) : V := (∏ j, initialVec w j)⁻¹ • initialVec w

private theorem vec_fixed (w : F) : concrete.ρ w (vec w) = vec w := by
  have h : concrete.ρ w (initialVec w) = initialVec w := (concrete.fixed w).choose_spec.1
  unfold vec
  rw [map_smul, h]

private theorem vec_prod (w : F) (hw : concrete.σ w ≠ 1) : (∏ j, vec w j) = 1 := by
  have h : Full (initialVec w) := (concrete.fixed w).choose_spec.2 hw
  have hn : (∏ j, initialVec w j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => h j)
  simp only [vec, Pi.smul_apply, smul_eq_mul]
  rw [scale_product, inv_mul_cancel₀ hn]

theorem vec_full (w : F) (hw : concrete.σ w ≠ 1) : Full (vec w) := by
  have hn : (∏ j, vec w j) ≠ 0 := by rw [vec_prod w hw]; exact one_ne_zero
  intro j
  exact Finset.prod_ne_zero_iff.mp hn j (Finset.mem_univ _)

private theorem fixed_pow {w : F} {v : V} (h : concrete.ρ w v = v) (r : ℕ) :
    (concrete.ρ w ^ r) v = v := by
  induction r with
  | zero => rw [pow_zero]; rfl
  | succ r ih => rw [pow_succ', LinearEquiv.mul_apply, ih, h]

/-- A moving word acts transitively on the coordinates. Propagating the
ratio at coordinate zero along this cycle gives a common scalar. -/
private theorem vec_unique (w : F) (hw : concrete.σ w ≠ 1) (v : V)
    (hv : concrete.ρ w v = v) (hp : (∏ j, v j) = 1) : vec w = v := by
  let c := v 0 / vec w 0
  have hc : v 0 = c * vec w 0 := (div_mul_cancel₀ _ (vec_full w hw 0)).symm
  obtain ⟨f, _, _, hf⟩ := Monomial.form w
  have hs : Monomial.shift w ≠ 0 := mt (Monomial.shift_zero w).mp hw
  have scale (j : k) : v j = c * vec w j := by
    let r := (j / Monomial.shift w).val
    have hr : j - (r : k) * Monomial.shift w = 0 := by
      unfold r
      rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hs, sub_self]
    have h1 := congrFun (fixed_pow hv r) j
    have h2 := congrFun (fixed_pow (vec_fixed w) r) j
    change (Monomial.ρ w ^ r) v j = v j at h1
    change (Monomial.ρ w ^ r) (vec w) j = vec w j at h2
    rw [Monomial.form_pow hf, hr] at h1 h2
    rw [← h1, ← h2, hc, mul_left_comm]
  simp_rw [scale] at hp
  rw [scale_product, vec_prod w hw, mul_one] at hp
  funext j
  rw [scale, hp, one_mul]

theorem vec_conj (u w : F) (hw : concrete.σ w ≠ 1) :
    vec (u * w * u⁻¹) = concrete.ρ u (vec w) := by
  have hs : concrete.σ (u * w * u⁻¹) ≠ 1 := by
    rw [map_mul, map_mul, map_inv, mul_comm (concrete.σ u), mul_inv_cancel_right]
    exact hw
  apply vec_unique _ hs
  · rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul,
      LinearEquiv.mul_apply, vec_fixed]
  · rw [product_invariant, vec_prod w hw]

theorem vec_eq (u v : F) (hu : concrete.σ u ≠ 1) (hv : concrete.σ v ≠ 1)
    (h : ∃ j : ℕ, concrete.ρ u = concrete.ρ v ^ j) : vec u = vec v := by
  apply vec_unique u hu _ _ (vec_prod v hv)
  obtain ⟨j, hj⟩ := h
  rw [hj]
  exact fixed_pow (vec_fixed v) j

end K126
