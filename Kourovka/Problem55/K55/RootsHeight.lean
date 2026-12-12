import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Order.Preorder.Finite

/-!
A uniform exponent for elements admitting roots of every dyadic order in a number
field. Their logarithmic height is zero, so Northcott's theorem applies.
-/

namespace K55

open Height

/-- Simultaneously satisfy a finite family of conditions on positive exponents,
provided each condition persists under taking positive multiples. -/
theorem common_positive_exponent {ι : Type*} [Finite ι] (P : ι → ℕ → Prop)
    (hex : ∀ i, ∃ d, 0 < d ∧ P i d)
    (hmul : ∀ i d m, P i d → P i (d * m)) :
    ∃ e, 0 < e ∧ ∀ i, P i e := by
  classical
  let := Fintype.ofFinite ι
  choose d hd hP using hex
  refine ⟨∏ i, d i, Finset.prod_pos (fun i _ ↦ hd i), ?_⟩
  intro i
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  rw [hm]
  exact hmul i (d i) m (hP i)

variable {K : Type*} [Field K] [NumberField K]

theorem logHeight_eq_zero_of_all_dyadic_roots {x : K}
    (h : ∀ n : ℕ, ∃ y : K, y ^ (2 ^ n : ℕ) = x) : logHeight₁ x = 0 := by
  choose y hy using h
  have hh (n : ℕ) : (↑(2 ^ n : ℕ) : ℝ) * logHeight₁ (y n) = logHeight₁ x := by
    rw [← logHeight₁_pow, hy]
  have hb (n : ℕ) : logHeight₁ (y n) ≤ logHeight₁ x := by
    rw [← hh n]
    have hpos : 0 < (2 ^ n : ℕ) := pow_pos (by decide) n
    exact le_mul_of_one_le_left (zero_le_logHeight₁ _) (by exact_mod_cast hpos)
  obtain ⟨i, j, hij, he⟩ :=
    (NumberField.finite_setOfPred_logHeight₁_le K (logHeight₁ x)).exists_lt_map_eq_of_forall_mem
      (f := y) hb
  have hlog : logHeight₁ (y j) = 0 := by
    by_contra hn
    have hmul := (hh i).trans (hh j).symm
    rw [he] at hmul
    have hp : (2 ^ i : ℕ) = 2 ^ j := Nat.cast_injective (R := ℝ) (mul_right_cancel₀ hn hmul)
    exact hij.ne (Nat.pow_right_injective (by decide : 1 < (2 : ℕ)) hp)
  rw [← hh j, hlog, mul_zero]

private theorem positive_exponent_of_height_zero {x : K} (hx : x ≠ 0)
    (hh : logHeight₁ x ≤ 0) : ∃ d : ℕ, 0 < d ∧ x ^ d = 1 := by
  have hb (n : ℕ) : logHeight₁ (x ^ n) ≤ 0 := by
    rw [logHeight₁_pow]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hh
  obtain ⟨i, j, hij, he⟩ :=
    (NumberField.finite_setOfPred_logHeight₁_le K 0).exists_lt_map_eq_of_forall_mem
      (f := fun n : ℕ ↦ x ^ n) hb
  refine ⟨j - i, Nat.sub_pos_of_lt hij, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero i hx)
  rw [← pow_add, Nat.add_sub_of_le hij.le, mul_one]
  exact he.symm

/-- In a number field one positive exponent works for every nonzero element
which has roots of all dyadic orders in the field. -/
theorem numberField_dyadic_exponent (K : Type*) [Field K] [NumberField K] :
    ∃ e : ℕ, 0 < e ∧ ∀ x : K, x ≠ 0 →
      (∀ n : ℕ, ∃ y : K, y ^ (2 ^ n : ℕ) = x) → x ^ e = 1 := by
  let s := {x : K | x ≠ 0 ∧ logHeight₁ x ≤ 0}
  have hs : s.Finite :=
    (NumberField.finite_setOfPred_logHeight₁_le K 0).subset fun _ h ↦ h.2
  have : Finite s := hs.to_subtype
  obtain ⟨e, he, h⟩ := common_positive_exponent (fun x : s ↦ fun d ↦ (x : K) ^ d = 1)
    (fun x ↦ positive_exponent_of_height_zero x.property.1 x.property.2)
    (fun _ _ _ h' ↦ by rw [pow_mul, h', one_pow])
  exact ⟨e, he, fun x hx hr ↦ h ⟨x, hx, (logHeight_eq_zero_of_all_dyadic_roots hr).le⟩⟩

end K55
