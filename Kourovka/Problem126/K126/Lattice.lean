import K126.Action

/-! The augmentation lattice extended by the cyclic permutation of its coordinates. -/

set_option autoImplicit false
noncomputable section
namespace K126

structure L where
  m : k → ℤ
  s : k
  aug : ∑ j, m j = 0

namespace L

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

@[ext] theorem ext {x y : L} (hm : ∀ j, x.m j = y.m j) (hs : x.s = y.s) : x = y := by
  cases x
  cases y
  congr
  exact funext hm

instance : Countable L := by
  apply Function.Injective.countable (f := fun x : L => (x.m, x.s))
  intro x y h
  exact ext (congrFun (congrArg Prod.fst h)) (congrArg Prod.snd h)

private theorem aug_shift (x : L) (r : k) : (∑ j, x.m (j - r)) = 0 := by
  rw [← x.aug]
  exact Finset.sum_equiv (Equiv.subRight r) (by simp) (by intros; rfl)

instance : One L := ⟨⟨fun _ => 0, 0, by simp⟩⟩
instance : Mul L where
  mul x y := ⟨fun j => x.m j + y.m (j - x.s), x.s + y.s, by
    rw [Finset.sum_add_distrib, x.aug, aug_shift, zero_add]⟩
instance : Inv L where
  inv x := ⟨fun j => -x.m (j - -x.s), -x.s, by
    rw [Finset.sum_neg_distrib, aug_shift, neg_zero]⟩

@[simp] theorem one_m (j : k) : (1 : L).m j = 0 := rfl
@[simp] theorem one_s : (1 : L).s = 0 := rfl
theorem mul_m (x y : L) (j : k) : (x * y).m j = x.m j + y.m (j - x.s) := rfl
theorem mul_s (x y : L) : (x * y).s = x.s + y.s := rfl
theorem inv_m (x : L) (j : k) : x⁻¹.m j = - x.m (j - -x.s) := rfl
theorem inv_s (x : L) : x⁻¹.s = -x.s := rfl

instance : Group L where
  mul_assoc x y z := by
    apply ext
    · intro j
      simp only [mul_m, mul_s, sub_sub, add_assoc]
    · simp only [mul_s, add_assoc]
  one_mul x := by
    apply ext <;> simp [mul_m, mul_s]
  mul_one x := by
    apply ext <;> simp [mul_m, mul_s]
  inv_mul_cancel x := by
    apply ext <;> simp [mul_m, mul_s, inv_m, inv_s]

def σ : L →* Multiplicative k where
  toFun x := Multiplicative.ofAdd x.s
  map_one' := rfl
  map_mul' _ _ := rfl

theorem σ_eq_one (x : L) : σ x = 1 ↔ x.s = 0 := by
  constructor
  · intro h; exact congrArg Multiplicative.toAdd h
  · intro h; exact congrArg Multiplicative.ofAdd h

theorem pow_s (x : L) (r : ℕ) : (x ^ r).s = (r : k) * x.s := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, mul_s, ih, Nat.cast_succ, add_mul, one_mul]

theorem pow_m (x : L) (r : ℕ) (j : k) :
    (x ^ r).m j = ∑ i ∈ Finset.range r, x.m (j - (i : k) * x.s) := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, mul_m, ih, pow_s, Finset.sum_range_succ]

/-- A nonzero rotation sums the seven translates of its translation part. -/
theorem moving (x : L) (h : σ x ≠ 1) : x ^ 7 = 1 := by
  have hs : x.s ≠ 0 := mt (σ_eq_one x).mpr h
  apply ext
  · intro j
    rw [pow_m, one_m, ← x.aug]
    refine Finset.sum_bij (fun i _ => j - (i : k) * x.s)
      (by intro i _; exact Finset.mem_univ _) ?_ ?_ (by intros; rfl)
    · intro i hi r hr he
      have h' : (i : k) = (r : k) := mul_right_cancel₀ hs (sub_right_inj.mp he)
      have ev := congrArg ZMod.val h'
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)] at ev
    · intro b _
      refine ⟨((j - b) / x.s).val, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
      rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hs, sub_sub_cancel]
  · rw [pow_s, one_s, ZMod.natCast_self, zero_mul]

theorem order (x : L) (h : σ x ≠ 1) : orderOf x = 7 := by
  apply orderOf_eq_prime (moving x h)
  intro hx
  exact h (hx ▸ map_one σ)

/-- No nontrivial translation has finite order. -/
theorem rigid (x : L) (h : σ x = 1) (hf : IsOfFinOrder x) : x = 1 := by
  have hs := (σ_eq_one x).mp h
  obtain ⟨r, hr, he⟩ := hf.exists_pow_eq_one
  apply ext
  · intro j
    have hm := congrArg (fun l : L => l.m j) he
    change (x ^ r).m j = (1 : L).m j at hm
    simp only [pow_m, hs, mul_zero, sub_zero, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, one_m] at hm
    have hr' : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
    exact (mul_eq_zero.mp hm).resolve_left hr'
  · exact hs

theorem eq_of_same_shift {x y : L} (h : σ x = σ y) (hf : IsOfFinOrder (x * y⁻¹)) :
    x = y := by
  apply mul_inv_eq_one.mp
  apply rigid _ _ hf
  rw [map_mul, map_inv, h, mul_inv_cancel]

def rotation : L := ⟨fun _ => 0, 1, by simp⟩
def translation : L :=
  ⟨fun j => (if j = 0 then 1 else 0) - (if j = 1 then 1 else 0), 0, by
    rw [Finset.sum_sub_distrib]
    simp⟩

def word : F →* L :=
  FreeGroup.lift (fun i => if i then translation else rotation)

theorem σ_word (w : F) : σ (word w) = concrete.σ w := by
  apply FreeGroup.lift_unique (σ.comp word)
    (f := fun i => if i then 1 else Multiplicative.ofAdd 1)
  intro i
  rw [MonoidHom.comp_apply]
  unfold word
  rw [FreeGroup.lift_apply_of]
  cases i <;> rfl

private def applyL (x : L) (v : V) : V := fun j => (2 : k) ^ x.m j * v (j - x.s)

private theorem applyL_one (v : V) : applyL 1 v = v := by
  funext j
  simp [applyL]

private theorem applyL_mul (x y : L) (v : V) :
    applyL (x * y) v = applyL x (applyL y v) := by
  funext j
  simp only [applyL, mul_m, mul_s, zpow_add₀ (by decide : (2 : k) ≠ 0), sub_sub, mul_assoc]

/-- The exponent at a coordinate is integral, including for inverse letters. -/
def ρ : L →* (V ≃ₗ[k] V) where
  toFun x := {
    toFun := applyL x
    invFun := applyL x⁻¹
    left_inv := fun v => by rw [← applyL_mul, inv_mul_cancel, applyL_one]
    right_inv := fun v => by rw [← applyL_mul, mul_inv_cancel, applyL_one]
    map_add' := by intro v w; funext j; exact mul_add _ _ _
    map_smul' := by intro r v; funext j; exact mul_left_comm _ _ _ }
  map_one' := LinearEquiv.ext applyL_one
  map_mul' x y := LinearEquiv.ext (applyL_mul x y)

theorem ρ_apply (x : L) (v : V) (j : k) : ρ x v j = (2 : k) ^ x.m j * v (j - x.s) := rfl

theorem ρ_word (w : F) : ρ (word w) = concrete.ρ w := by
  apply FreeGroup.lift_unique (ρ.comp word)
    (f := fun i => if i then Monomial.D else Monomial.S)
  intro i
  rw [MonoidHom.comp_apply]
  unfold word
  rw [FreeGroup.lift_apply_of]
  apply LinearEquiv.ext
  intro v
  funext j
  cases i
  · change ρ rotation v j = v (j - 1)
    rw [ρ_apply]
    change (2 : k) ^ (0 : ℤ) * v (j - 1) = _
    rw [zpow_zero, one_mul]
  · change ρ translation v j = Monomial.d j * v j
    rw [ρ_apply]
    have hd : (2 : k) ^ translation.m j = Monomial.d j := by
      have h2 : (2 : k)⁻¹ = 4 := by
        apply mul_left_cancel₀ (by decide : (2 : k) ≠ 0)
        rw [mul_inv_cancel₀ (by decide : (2 : k) ≠ 0)]
        decide
      by_cases hj : j = 0
      · subst j
        simp [translation, Monomial.d]
      · by_cases hj' : j = 1
        · simp [translation, Monomial.d, hj', h2]
        · simp [translation, Monomial.d, hj, hj']
    rw [hd]
    change Monomial.d j * v (j - 0) = _
    rw [sub_zero]

end L
end K126
