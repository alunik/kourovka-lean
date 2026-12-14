import K1745.Base

/-! The monomial subgroup and its normal diagonal subgroup. -/

namespace K1745

open scoped Fin.CommRing

theorem rot_zero (i : Fin 6) : rot 0 i = i := by
  unfold rot
  split
  · exact (by assumption : i = 5).symm
  · apply Fin.ext
    simp only [Fin.val_zero, Nat.add_zero]
    omega

private theorem rot_comp (k l : Fin 5) (i : Fin 6) :
    rot l (rot k i) = rot (k + l) i := by
  by_cases hi : i = 5
  · simp [rot, hi]
  simp only [rot, hi, ite_false]
  split
  · rename_i h
    have he := congrArg Fin.val h
    change (i.val + k.val) % 5 = 5 at he
    omega
  · apply Fin.ext
    simp only [Fin.val_add]
    omega

private theorem one_diagonal : Diagonal 1 := by
  refine ⟨fun _ => 1, fun _ => one_pow 11, ?_⟩
  intro v i
  change v i = 1 * v (rot 0 i)
  rw [one_mul, rot_zero]

private theorem mul_data {x y : G} {k l : Fin 5} {c d : V}
    (hc : Weights c) (hx : Acts x k c) (hd : Weights d) (hy : Acts y l d) :
    ∃ e, Weights e ∧ Acts (x * y) (k + l) e := by
  refine ⟨fun i => c i * d (rot k i), ?_, ?_⟩
  · intro i
    rw [mul_pow, hc, hd, one_mul]
  · intro v i
    change x (y v) i = c i * d (rot k i) * v (rot (k + l) i)
    rw [hx, hy, rot_comp, mul_assoc]

private theorem inv_data {x : G} {k : Fin 5} {c : V}
    (hc : Weights c) (hx : Acts x k c) :
    ∃ d, Weights d ∧ Acts x⁻¹ (-k) d := by
  -- The tenth power inverts each weight because its eleventh power is one.
  refine ⟨fun i => c (rot (-k) i) ^ 10, ?_, ?_⟩
  · intro i
    change (c (rot (-k) i) ^ 10) ^ 11 = 1
    rw [← pow_mul, Nat.mul_comm 10 11, pow_mul, hc, one_pow]
  · intro v i
    have h := hx (x.symm v) (rot (-k) i)
    rw [LinearEquiv.apply_symm_apply, rot_comp, neg_add_cancel, rot_zero] at h
    change x.symm v i = c (rot (-k) i) ^ 10 * v (rot (-k) i)
    have hinv : c (rot (-k) i) ^ 10 * c (rot (-k) i) = 1 := by
      rw [← pow_succ]
      exact hc _
    rw [h, ← mul_assoc, hinv, one_mul]

def H : Subgroup G where
  carrier := {x | Monomial x}
  one_mem' := ⟨0, one_diagonal⟩
  mul_mem' := by
    rintro x y ⟨k, c, hc, hx⟩ ⟨l, d, hd, hy⟩
    exact ⟨k + l, mul_data hc hx hd hy⟩
  inv_mem' := by
    rintro x ⟨k, c, hc, hx⟩
    exact ⟨-k, inv_data hc hx⟩

def D : Subgroup G where
  carrier := {x | Diagonal x}
  one_mem' := one_diagonal
  mul_mem' := by
    rintro x y ⟨c, hc, hx⟩ ⟨d, hd, hy⟩
    have h := mul_data hc hx hd hy
    rw [zero_add] at h
    exact h
  inv_mem' := by
    rintro x ⟨c, hc, hx⟩
    have h := inv_data hc hx
    rw [neg_zero] at h
    exact h

theorem D_le_H : D ≤ H := fun _ hx => ⟨0, hx⟩

theorem D_normal : (D.subgroupOf H).Normal := by
  constructor
  intro x hx y
  change Diagonal (x : G) at hx
  obtain ⟨d, hd, hdx⟩ := hx
  obtain ⟨k, c, _, hcy⟩ := (show Monomial (y : G) from y.property)
  change Diagonal ((y : G) * (x : G) * (y : G)⁻¹)
  refine ⟨fun i => d (rot k i), ?_, ?_⟩
  · exact fun i => hd (rot k i)
  · intro v i
    have h := hcy ((y : G).symm v) i
    rw [LinearEquiv.apply_symm_apply] at h
    change (y : G) ((x : G) ((y : G).symm v)) i = d (rot k i) * v (rot 0 i)
    rw [hcy, hdx, rot_zero, rot_zero, mul_left_comm, ← h]

end K1745
