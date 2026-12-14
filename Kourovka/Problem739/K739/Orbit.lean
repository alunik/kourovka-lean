import K739.Defs

/-!
The rank of a cyclic norm operator on rational arrays for a free action.
The trace on arrays counts fixed pairs. The trace on the range comes from
the fact that the norm acts there by multiplication by the period.
-/

noncomputable section
open scoped BigOperators
open Equiv
namespace K739

variable {X : Type}

/-- Sum the first `n` translates of a rational array. -/
def normOp (g : Perm X) (n : ℕ) : V X →ₗ[ℚ] V X where
  toFun y := ∑ i ∈ Finset.range n, act (g ^ i) y
  map_add' := by
    intro y z
    simp only [act_add, Finset.sum_add_distrib]
  map_smul' := by
    intro a y
    change (∑ i ∈ Finset.range n, act (g ^ i) (a • y)) =
      a • ∑ i ∈ Finset.range n, act (g ^ i) y
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => rfl

theorem normOp_apply (g : Perm X) (n : ℕ) (y : V X) :
    normOp g n y = ∑ i ∈ Finset.range n, act (g ^ i) y := rfl

private theorem norm_fixed (g : Perm X) (n : ℕ) (hp : g ^ n = 1) (y : V X) :
    act g (normOp g n y) = normOp g n y := by
  have hsum (u : ℕ → V X) :
      act g (∑ i ∈ Finset.range n, u i) = ∑ i ∈ Finset.range n, act g (u i) := by
    funext v
    simp only [act, Finset.sum_apply]
  rw [normOp_apply, hsum]
  simp_rw [← act_mul, ← pow_succ']
  have h := Finset.sum_range_succ' (fun i => act (g ^ i) y) n
  rw [Finset.sum_range_succ, hp, pow_zero] at h
  exact (add_right_cancel h).symm

private theorem norm_on_range (g : Perm X) (n : ℕ) (hp : g ^ n = 1) :
    (normOp g n).rangeRestrict.comp (normOp g n).range.subtype =
      n • (LinearMap.id : (normOp g n).range →ₗ[ℚ] (normOp g n).range) := by
  apply LinearMap.ext
  intro y
  have hfix : act g y.val = y.val := by
    obtain ⟨z, hz⟩ := y.property
    rw [← hz]
    exact norm_fixed g n hp z
  have hpow : ∀ i : ℕ, act (g ^ i) y.val = y.val := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', act_mul, ih, hfix]
  apply Subtype.ext
  change normOp g n y.val = n • y.val
  simp [normOp_apply, hpow]

variable [Fintype X]

/-- In the coordinate basis all nonidentity terms have zero diagonal. -/
private theorem trace_norm (g : Perm X) (n : ℕ) (hn : 0 < n)
    (hf : ∀ i : ℕ, 0 < i → i < n → ∀ x : X, (g ^ i) x ≠ x) :
    LinearMap.trace ℚ (V X) (normOp g n) = (Module.finrank ℚ (V X) : ℚ) := by
  classical
  rw [← LinearMap.trace_id, LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ (X × X)),
    LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ (X × X))]
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    LinearMap.id_apply, normOp_apply, Finset.sum_apply]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
  · rw [pow_zero, act_one]
  · intro i hi hi0
    have hne : push (g ^ i)⁻¹ v ≠ v := by
      intro he
      apply hf i (Nat.pos_of_ne_zero hi0) (Finset.mem_range.mp hi) v.1
      simpa [push] using (congrArg (g ^ i) (congrArg Prod.fst he)).symm
    rw [act, Pi.basisFun_apply, Pi.single_eq_of_ne hne]

/-- If a permutation has period `n` and no nonidentity power before `n` fixes
a point, its cyclic norm on arrays has rank equal to the dimension divided by `n`. -/
theorem norm_rank (g : Perm X) (n : ℕ) (hn : 0 < n) (hp : g ^ n = 1)
    (hf : ∀ i : ℕ, 0 < i → i < n → ∀ x : X, (g ^ i) x ≠ x) :
    n * Module.finrank ℚ (LinearMap.range (normOp g n)) = Module.finrank ℚ (V X) := by
  have h := LinearMap.trace_comp_comm' (normOp g n).rangeRestrict (normOp g n).range.subtype
  rw [LinearMap.subtype_comp_rangeRestrict, trace_norm g n hn hf, norm_on_range g n hp,
    map_nsmul, LinearMap.trace_id, nsmul_eq_mul] at h
  exact_mod_cast h.symm

end K739
