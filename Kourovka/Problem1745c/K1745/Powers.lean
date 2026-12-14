import K1745.Base

/-! The power test for a monomial matrix whose permutation is a cyclic shift. -/
namespace K1745

local instance prime23 : Fact (Nat.Prime 23) := ⟨by decide⟩

theorem monomial_pres {y : G} (h : Monomial y) : Pres y := by
  obtain ⟨k,d,hd,hy⟩ := h
  have hn : d 5 ≠ 0 := by
    intro hz
    have := hd 5
    simp [hz] at this
  intro v
  rw [hy, show rot k 5 = 5 by simp [rot]]
  simp [hn]

private theorem diag_pow {y : G} {d : V} (h : Acts y 0 d)
    (n : ℕ) (v : V) (i : Fin 6) : (y ^ n : G) v i = d i ^ n * v i := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul]; rfl
  | succ n ih =>
    have he : ∀ j : Fin 6, rot 0 j = j := by decide
    rw [pow_succ', LinearEquiv.mul_apply, h, he, ih, pow_succ', mul_assoc]

set_option maxHeartbeats 800000 in
private theorem five_weights (k : Fin 5) (hk : k ≠ 0) (d v : V)
    (i : Fin 6) (hi : i ≠ 5) :
    d i * (d (rot k i) * (d (rot k (rot k i)) * (d (rot k (rot k (rot k i))) *
       (d (rot k (rot k (rot k (rot k i)))) *
         v (rot k (rot k (rot k (rot k (rot k i))))))))) =
    (d 0 * d 1 * d 2 * d 3 * d 4) * v i := by
  fin_cases k <;> fin_cases i <;> first | exact (hk rfl).elim | exact (hi rfl).elim |
    (simp only [rot, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, Fin.coe_ofNat_eq_mod,
      Nat.reduceMod, Nat.reduceAdd, ite_false]; ring)

theorem monomial_good {y : G} (h : Monomial y) : Good y := by
  obtain ⟨k,d,hd,hy⟩ := h
  unfold Acts at hy
  by_cases hk : k = 0
  · subst k
    left
    apply LinearEquiv.ext
    intro v
    funext i
    rw [diag_pow hy, hd i, one_mul]
    rfl
  right
  refine ⟨d 0 * d 1 * d 2 * d 3 * d 4, ?_⟩
  intro v hv
  funext i
  rw [Pi.smul_apply, smul_eq_mul]
  have power : y ^ (5 : ℕ) = y * (y * (y * (y * y))) := by
    rw [pow_succ', pow_succ', pow_succ', pow_succ', pow_one]
  by_cases hi : i = 5
  · subst i
    have hs : rot k 5 = 5 := by simp [rot]
    simp only [power,
      LinearEquiv.mul_apply, hy, hs, hv, mul_zero]
  · simp only [power,
      LinearEquiv.mul_apply, hy]
    exact five_weights k hk d v i hi

end K1745
