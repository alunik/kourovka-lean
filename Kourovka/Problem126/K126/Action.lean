import K126.Base

/-! The determinant-one monomial action used for the counterexample. -/

set_option autoImplicit false
noncomputable section
namespace K126
namespace Monomial

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev AutV := V ≃ₗ[k] V

def d (j : k) : k := if j = 0 then 2 else if j = 1 then 4 else 1

theorem d_cube : ∀ j : k, d j ^ 3 = 1 := by decide
theorem d_prod : (∏ j : k, d j) = 1 := by decide

def S : AutV where
  toFun v j := v (j - 1)
  invFun v j := v (j + 1)
  left_inv v := by funext j; simp
  right_inv v := by funext j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def D : AutV where
  toFun v j := d j * v j
  invFun v j := d j ^ 2 * v j
  left_inv v := by
    funext j
    change d j ^ 2 * (d j * v j) = _
    rw [← mul_assoc, ← pow_succ, d_cube, one_mul]
  right_inv v := by
    funext j
    change d j * (d j ^ 2 * v j) = _
    rw [← mul_assoc, ← pow_succ', d_cube, one_mul]
  map_add' v w := by funext j; exact mul_add _ _ _
  map_smul' r v := by funext j; exact mul_left_comm _ _ _

def ρ : F →* AutV := FreeGroup.lift (fun i => if i then D else S)
def σ : F →* Multiplicative k :=
  FreeGroup.lift (fun i => if i then 1 else Multiplicative.ofAdd 1)

def shift (w : F) : k := (σ w).toAdd
theorem shift_zero (w : F) : shift w = 0 ↔ σ w = 1 := by
  constructor
  · intro h; exact congrArg Multiplicative.ofAdd h
  · intro h; exact congrArg Multiplicative.toAdd h

theorem shift_mul (x y : F) : shift (x * y) = shift x + shift y := by
  unfold shift
  rw [map_mul]
  rfl

theorem shift_inv (x : F) : shift x⁻¹ = - shift x := by
  unfold shift
  rw [map_inv]
  rfl

theorem a_act : ρ a = S := FreeGroup.lift_apply_of
theorem b_act : ρ b = D := FreeGroup.lift_apply_of
theorem a_shift : shift a = 1 := by
  unfold shift σ a
  rw [FreeGroup.lift_apply_of]
  rfl
theorem b_shift : shift b = 0 := by
  unfold shift σ b
  rw [FreeGroup.lift_apply_of]
  rfl

/-- The output coordinate at `j` comes from `j - shift w`. Its multiplier is a
cube root of unity, and the product of all seven multipliers is one. -/
theorem form (w : F) :
    ∃ f : k → k, (∀ j : k, f j ^ 3 = 1) ∧ (∏ j : k, f j) = 1 ∧
      ∀ (v : V) (j : k), ρ w v j = f j * v (j - shift w) := by
  induction w using FreeGroup.induction_on with
  | one =>
    refine ⟨fun _ => 1, by simp, by simp, ?_⟩
    intro v j
    rw [map_one, (shift_zero 1).mpr (map_one σ), sub_zero, one_mul]
    rfl
  | of i =>
    cases i
    · change ∃ f : k → k, _ ∧ _ ∧ ∀ (v : V) (j : k), ρ a v j = f j * v (j - shift a)
      rw [a_act, a_shift]
      exact ⟨fun _ => 1, by simp, by simp, fun v j => (one_mul (v (j - 1))).symm⟩
    · change ∃ f : k → k, _ ∧ _ ∧ ∀ (v : V) (j : k), ρ b v j = f j * v (j - shift b)
      rw [b_act, b_shift]
      exact ⟨d, d_cube, d_prod, fun _ j => by rw [sub_zero]; rfl⟩
  | inv_of i _ =>
    cases i
    · change ∃ f : k → k, _ ∧ _ ∧ ∀ (v : V) (j : k), ρ a⁻¹ v j = f j * v (j - shift a⁻¹)
      rw [map_inv, a_act, shift_inv, a_shift]
      refine ⟨fun _ => 1, by simp, by simp, ?_⟩
      intro v j
      rw [sub_neg_eq_add, one_mul]
      rfl
    · change ∃ f : k → k, _ ∧ _ ∧ ∀ (v : V) (j : k), ρ b⁻¹ v j = f j * v (j - shift b⁻¹)
      rw [map_inv, b_act, shift_inv, b_shift, neg_zero]
      refine ⟨fun j => d j ^ 2, ?_, ?_, ?_⟩
      · intro j
        rw [← pow_mul, Nat.mul_comm, pow_mul, d_cube, one_pow]
      · rw [Finset.prod_pow, d_prod, one_pow]
      · intro v j
        rw [sub_zero]
        rfl
  | mul x y hx hy =>
    obtain ⟨f, hf, hpf, hfx⟩ := hx
    obtain ⟨g, hg, hpg, hgy⟩ := hy
    refine ⟨fun j => f j * g (j - shift x), ?_, ?_, ?_⟩
    · intro j
      rw [mul_pow, hf, hg, one_mul]
    · rw [Finset.prod_mul_distrib, hpf, one_mul, ← hpg]
      exact Finset.prod_equiv (Equiv.subRight (shift x)) (by simp) (by intros; rfl)
    · intro v j
      rw [map_mul, LinearEquiv.mul_apply, hfx, hgy, shift_mul, sub_sub, mul_assoc]

theorem form_pow {w : F} {f : k → k}
    (hf : ∀ (v : V) (j : k), ρ w v j = f j * v (j - shift w))
    (i : ℕ) (v : V) (j : k) :
    (ρ w ^ i) v j =
    (∏ l ∈ Finset.range i, f (j - (l : k) * shift w)) * v (j - (i : k) * shift w) := by
  induction i generalizing v with
  | zero =>
    rw [pow_zero, Finset.range_zero, Finset.prod_empty, one_mul, Nat.cast_zero,
      zero_mul, sub_zero]
    rfl
  | succ i ih =>
    rw [pow_succ, LinearEquiv.mul_apply, ih, hf, Finset.prod_range_succ, Nat.cast_succ,
      add_mul, one_mul, sub_sub, mul_assoc]

/-- A nonzero shift visits each coordinate once in seven steps. -/
theorem cycle_prod (f : k → k) (j t : k) (ht : t ≠ 0) :
    (∏ i ∈ Finset.range 7, f (j - (i : k) * t)) = ∏ l : k, f l := by
  refine Finset.prod_bij (fun i _ => j - (i : k) * t)
    (by intro i _; exact Finset.mem_univ _) ?_ ?_ (by intros; rfl)
  · intro i hi r hr h
    have h' : (i : k) = (r : k) := mul_right_cancel₀ ht (sub_right_inj.mp h)
    have ev := congrArg ZMod.val h'
    rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)] at ev
  · intro b _
    refine ⟨((j - b) / t).val, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
    rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ ht, sub_sub_cancel]

theorem moving (w : F) (h : σ w ≠ 1) : ρ (w ^ 7) = 1 := by
  obtain ⟨f, _, hp, hf⟩ := form w
  have hs : shift w ≠ 0 := mt (shift_zero w).mp h
  rw [map_pow]
  apply LinearEquiv.ext
  intro v
  funext j
  rw [form_pow hf, cycle_prod f j _ hs, hp, one_mul, ZMod.natCast_self, zero_mul, sub_zero]
  rfl

theorem preserves (w : F) (v : V) (h : Full v) : Full (ρ w v) := by
  obtain ⟨f, hc, _, hf⟩ := form w
  intro j
  rw [hf]
  refine mul_ne_zero ?_ (h _)
  intro h0
  have e := hc j
  simp [h0] at e

theorem diagonal (w : F) (v : V) (h : σ w = 1) (hv : v 0 = 0) : ρ w v 0 = 0 := by
  obtain ⟨f, _, _, hf⟩ := form w
  rw [hf, (shift_zero w).mpr h, sub_zero, hv, mul_zero]

/-- For nonzero shift, the orbit sum of the zeroth basis vector is fixed.
Its zeroth coordinate is one, so transitivity makes every coordinate nonzero. -/
theorem fixed (w : F) : ∃ v : V, ρ w v = v ∧ (σ w ≠ 1 → Full v) := by
  by_cases h : σ w = 1
  · exact ⟨0, map_zero _, fun hn => (hn h).elim⟩
  have hs : shift w ≠ 0 := mt (shift_zero w).mp h
  obtain ⟨f, _, _, hf⟩ := form w
  let e : V := fun j => if j = 0 then 1 else 0
  let q : ℕ → V := fun i => (ρ w ^ i) e
  let v : V := ∑ i ∈ Finset.range 7, q i
  have step (i : ℕ) : ρ w (q i) = q (i + 1) := by
    dsimp only [q]
    rw [pow_succ', LinearEquiv.mul_apply]
  have circ : q 7 = q 0 := by
    dsimp only [q]
    rw [← map_pow, moving w h, pow_zero]
  have hv : ρ w v = v := by
    dsimp only [v]
    rw [map_sum]
    simp_rw [step]
    calc
      _ = (∑ i ∈ Finset.range 6, q (i + 1)) + q 7 :=
        Finset.sum_range_succ (fun i => q (i + 1)) 6
      _ = (∑ i ∈ Finset.range 6, q (i + 1)) + q 0 := by rw [circ]
      _ = _ := (Finset.sum_range_succ' q 6).symm
  have hv0 : v 0 = 1 := by
    dsimp only [v]
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem 0 (by simp)]
    · dsimp only [q]
      rw [pow_zero]
      change e 0 = 1
      simp [e]
    · intro i hi hn
      have hi' : (i : k) ≠ 0 := by
        intro hi0
        apply hn
        rw [← ZMod.val_natCast_of_lt (Finset.mem_range.mp hi), hi0]
        rfl
      have hn' : 0 - (i : k) * shift w ≠ 0 := by
        rw [zero_sub]
        exact neg_ne_zero.mpr (mul_ne_zero hi' hs)
      dsimp only [q]
      rw [form_pow hf]
      simp only [e, ite_eq_right hn', mul_zero]
  have vi (i : ℕ) : (ρ w ^ i) v = v := by
    induction i with
    | zero => rw [pow_zero]; rfl
    | succ i ih => rw [pow_succ', LinearEquiv.mul_apply, ih, hv]
  refine ⟨v, hv, ?_⟩
  intro _ j hj
  have he := congrFun (vi ((-j) / shift w).val) 0
  rw [form_pow hf, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hs, zero_sub, neg_neg,
    hj, mul_zero, hv0] at he
  exact zero_ne_one he

end Monomial

open Monomial in
noncomputable def concrete : Action where
  ρ := ρ
  σ := σ
  fixed := fixed
  moving := moving
  preserves := preserves
  diagonal := diagonal
  shift := by
    intro h
    have hz := (shift_zero a).mpr h
    rw [a_shift] at hz
    exact (by decide : (1 : k) ≠ 0) hz
  at_a v j := by rw [a_act]; rfl
  at_b v j := by rw [b_act]; rfl

end K126
