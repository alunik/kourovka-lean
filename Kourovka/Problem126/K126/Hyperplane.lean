import K126.Relation

/-! The inverse image of the coordinate hyperplane in the free group. -/
set_option autoImplicit false
open scoped Pointwise
open Subgroup
noncomputable section
namespace K126.Charge

variable (d : Charge)
include d

theorem one : d.φ 1 = 0 := by
  have e := d.mul R.one_mem R.one_mem
  rw [one_mul] at e
  exact (add_left_cancel (e.symm.trans (add_zero _).symm))

theorem inv {x : F} (hx : x ∈ R) : d.φ x⁻¹ = -d.φ x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← d.mul (R.inv_mem hx) hx, inv_mul_cancel, d.one]

theorem pow {x : F} (hx : x ∈ R) (j : ℕ) (i : k) :
    d.φ (x ^ j) i = (j : k) * d.φ x i := by
  induction j with
  | zero => simp [d.one]
  | succ j ih =>
    rw [pow_succ, d.mul (R.pow_mem hx j) hx, Pi.add_apply, ih, Nat.cast_succ, add_mul, one_mul]

def H : Subgroup F where
  carrier := {x | x ∈ R ∧ d.φ x 0 = 0}
  one_mem' := ⟨R.one_mem, by rw [d.one]; rfl⟩
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨R.mul_mem hx hy, ?_⟩
    rw [d.mul hx hy, Pi.add_apply, hx', hy', add_zero]
  inv_mem' := by
    rintro x ⟨hx,hx'⟩
    refine ⟨R.inv_mem hx, ?_⟩
    rw [d.inv hx, Pi.neg_apply, hx', neg_zero]

theorem seven (x : F) (hx : x ∈ d.H) : x ^ 7 ∈ d.H.normalCore := by
  intro g
  have hg : g * x * g⁻¹ ∈ R := Subgroup.Normal.conj_mem _ hx.1 _
  rw [← conj_pow]
  refine ⟨R.pow_mem hg _, ?_⟩
  rw [d.pow hg, ZMod.natCast_self, zero_mul]

theorem still {x : F} (hx : concrete.σ x = 1) {y : F} (hy : y ∈ d.H) :
    x * y * x⁻¹ ∈ d.H := by
  refine ⟨Subgroup.Normal.conj_mem _ hy.1 _, ?_⟩
  rw [d.conj x hy.1]
  exact concrete.diagonal x _ hx hy.2

theorem adjust {X : Subgroup F} {x : F} (hx : x ∈ X) (h : concrete.σ x ≠ 1)
    {y : F} (hy : y ∈ R) :
    ∃ t ∈ X, y * t⁻¹ ∈ d.H ∧ t⁻¹ * y ∈ d.H := by
  let w := x ^ 343
  have hw : w ∈ R := memR h
  have hw0 : d.φ w 0 ≠ 0 := d.power x h 0
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let c := d.φ y 0 / d.φ w 0
  have e : d.φ (w ^ c.val) 0 = d.φ y 0 := by
    rw [d.pow hw, ZMod.natCast_zmod_val]
    exact div_mul_cancel₀ _ hw0
  have ht := R.pow_mem hw c.val
  refine ⟨w ^ c.val, X.pow_mem (X.pow_mem hx _) _, ⟨R.mul_mem hy (R.inv_mem ht), ?_⟩,
    ⟨R.mul_mem (R.inv_mem ht) hy, ?_⟩⟩
  · rw [d.mul hy (R.inv_mem ht), d.inv ht, Pi.add_apply, Pi.neg_apply, e, add_neg_cancel]
  · rw [d.mul (R.inv_mem ht) hy, d.inv ht, Pi.add_apply, Pi.neg_apply, e, neg_add_cancel]

theorem permute (X : Subgroup F) :
    (d.H : Set F) * (X : Set F) = (X : Set F) * (d.H : Set F) := by
  by_cases h : ∀ x ∈ X, concrete.σ x = 1
  · apply Set.Subset.antisymm
    · rintro _ ⟨y, hy, x, hx, rfl⟩
      have e := d.still (h _ (X.inv_mem hx)) hy
      exact Set.mem_mul.mpr ⟨x, hx, _, e, by group⟩
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      exact Set.mem_mul.mpr ⟨_, d.still (h _ hx) hy, x, hx, by group⟩
  push Not at h
  obtain ⟨x, hx, hs⟩ := h
  have sub : (d.H : Set F) ⊆ (R : Set F) := fun _ hy => hy.1
  have e : (R : Set F) * (X : Set F) = (X : Set F) * (R : Set F) := by
    rw [← R.normal_mul X, ← X.mul_normal R, sup_comm]
  apply Set.Subset.antisymm
  · refine (Set.mul_subset_mul sub (Set.Subset.refl _)).trans ?_
    rw [e]
    rintro _ ⟨u, hu, y, hy, rfl⟩
    obtain ⟨t, ht, _, ht'⟩ := d.adjust hx hs hy
    exact Set.mem_mul.mpr ⟨_, X.mul_mem hu ht, _, ht', by group⟩
  · refine (Set.mul_subset_mul (Set.Subset.refl _) sub).trans ?_
    rw [← e]
    rintro _ ⟨y, hy, u, hu, rfl⟩
    obtain ⟨t, ht, ht', _⟩ := d.adjust hx hs hy
    exact Set.mem_mul.mpr ⟨_, ht', _, X.mul_mem ht hu, by group⟩
end K126.Charge
