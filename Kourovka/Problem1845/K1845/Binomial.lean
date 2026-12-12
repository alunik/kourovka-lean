import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.Ring

/-!
# A sparse Pascal triangle

After multiplying row i by (-1)^i, an alternating Pascal triangle is a sum
of translated binomial columns with positive Pascal recursion. We prove
independence of the columns by eliminating a column and decreasing the
upper binomial argument by one. This avoids a determinant formula.
-/

namespace K1845

namespace Binomial

variable {p : ℕ} [Fact p.Prime]

private theorem cast_diff_ne {a b : ℕ} (ha : a < p) (hb : b < p) (hne : a ≠ b) :
    (a : ZMod p) - b ≠ 0 := by
  intro hz
  have he := (ZMod.natCast_eq_natCast_iff' a b p).mp (sub_eq_zero.mp hz)
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at he
  exact hne he

private theorem cast_gap_ne {t k i : ℕ} (ht : t < p) (h : k + i < t) :
    (t : ZMod p) - k - i ≠ 0 := by
  rw [sub_sub, ← Nat.cast_add]
  exact cast_diff_ne ht (h.trans ht) h.ne'

/-- Eliminate one column x by replacing a row entry a at column k by
(k-x)a/(t-k-i). Consecutive rows still obey the same ratio with t-1. -/
private theorem no_zero_rows {s t : ℕ} (K : Finset ℕ) (A : ℕ → ℕ → ZMod p)
    (hn : K.Nonempty) (hc : K.card ≤ s) (ht : t < p)
    (bounds : ∀ k ∈ K, s ≤ k ∧ k+s ≤ t)
    (first : ∀ k ∈ K, A 0 k ≠ 0)
    (step : ∀ i, i+1 < s → ∀ k ∈ K,
      ((t : ZMod p) - k - i) * A (i+1) k = ((k : ZMod p) - i) * A i k)
    (rows : ∀ i, i < s → ∑ k ∈ K, A i k = 0) : False := by
  induction s generalizing t K A with
  | zero =>
    have := Finset.card_pos.mpr hn
    omega
  | succ s ih =>
    obtain ⟨x, hx⟩ := hn
    have hx' := bounds x hx
    by_cases hne : (K.erase x).Nonempty
    · let B : ℕ → ℕ → ZMod p := fun i k =>
        ((k : ZMod p) - x) * A i k / ((t : ZMod p) - k - i)
      have den (i : ℕ) (hi : i < s) (k : ℕ) (hk : k ∈ K) :
          (t : ZMod p) - k - i ≠ 0 := by
        have := bounds k hk
        exact cast_gap_ne ht (by omega)
      have scale (i : ℕ) (hi : i < s) (k : ℕ) (hk : k ∈ K) :
          ((t : ZMod p) - k - i) * B i k = ((k : ZMod p) - x) * A i k := by
        exact mul_div_cancel₀ _ (den i hi k hk)
      have next (i : ℕ) (hi : i < s) (k : ℕ) (hk : k ∈ K) :
          ((k : ZMod p) - i) * B i k = ((k : ZMod p) - x) * A (i+1) k := by
        apply mul_left_cancel₀ (den i hi k hk)
        rw [mul_left_comm, scale i hi k hk]
        rw [mul_left_comm ((t : ZMod p) - k - i) _ (A (i+1) k),
          step i (by omega) k hk]
        ring
      apply ih (t := t-1) (K.erase x) B hne
      · rw [Finset.card_erase_of_mem hx]
        omega
      · omega
      · intro k hk
        have := bounds k (Finset.mem_of_mem_erase hk)
        omega
      · intro k hk
        obtain ⟨hne', hk'⟩ := Finset.mem_erase.mp hk
        have := bounds k hk'
        exact div_ne_zero
          (mul_ne_zero (cast_diff_ne (by omega) (by omega) hne') (first k hk'))
          (cast_gap_ne ht (by omega))
      · intro i hi k hk
        have hk' := Finset.mem_of_mem_erase hk
        rw [show ((↑(t-1) : ZMod p) - k - i) = ((t : ZMod p) - k - ↑(i+1)) by
          rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_add, Nat.cast_one]
          ring]
        exact (scale (i+1) hi k hk').trans (next i (by omega) k hk').symm
      · intro i hi
        have eq (k : ℕ) (hk : k ∈ K) :
            ((t : ZMod p) - i - i) * B i k =
              ((t : ZMod p) - x - i) * A (i+1) k - ((x : ZMod p) - i) * A i k := by
          rw [show ((t : ZMod p) - i - i) =
            ((t : ZMod p) - k - i) + ((k : ZMod p) - i) by ring,
            add_mul, scale i hi k hk, next i hi k hk,
            show ((t : ZMod p) - x - i) =
              ((t : ZMod p) - k - i) + ((k : ZMod p) - x) by ring,
            add_mul, step i (by omega) k hk]
          ring
        have hz : ∑ k ∈ K, B i k = 0 := by
          apply mul_left_cancel₀ (cast_gap_ne (p := p) (k := i) (i := i) ht (by omega))
          rw [mul_zero, Finset.mul_sum, Finset.sum_congr rfl eq, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, rows i (by omega), rows (i+1) (by omega)]
          ring
        rw [← Finset.add_sum_erase K (B i) hx, show B i x = 0 by simp [B], zero_add] at hz
        exact hz
    · have hz := rows 0 (Nat.succ_pos s)
      rw [← Finset.add_sum_erase K (A 0) hx, Finset.not_nonempty_iff_eq_empty.mp hne,
        Finset.sum_empty, add_zero] at hz
      exact first x hx hz

/-- Contribution of the kth adjacent entry to the signed row i. -/
private def coeff (p i j k : ℕ) : ZMod p :=
  if i ≤ k ∧ k < j then
    (-1 : ZMod p)^k * (Nat.choose (j-1-k) (k-i) : ZMod p)
  else 0

private theorem coeff_step {i j : ℕ} (hij : i < j) (k : ℕ) :
    coeff p i (j+1) k = coeff p i j k + coeff p (i+1) j k := by
  unfold coeff
  by_cases hki : k < i
  · simp only [ite_eq_right (show ¬(i ≤ k ∧ k < j+1) by omega),
      ite_eq_right (show ¬(i ≤ k ∧ k < j) by omega),
      ite_eq_right (show ¬(i+1 ≤ k ∧ k < j) by omega), add_zero]
  by_cases hkj : j ≤ k
  · rw [ite_eq_right (show ¬(i ≤ k ∧ k < j) by omega),
        ite_eq_right (show ¬(i+1 ≤ k ∧ k < j) by omega), add_zero]
    split
    · rw [Nat.choose_eq_zero_of_lt (by omega : j+1-1-k < k-i), Nat.cast_zero, mul_zero]
    · rfl
  rw [ite_eq_left (show i ≤ k ∧ k < j+1 by omega),
    ite_eq_left (show i ≤ k ∧ k < j by omega)]
  by_cases hik : i = k
  · subst k
    simp
  rw [ite_eq_left (show i+1 ≤ k ∧ k < j by omega),
    show j+1-1-k = (j-1-k)+1 by omega, show k-i = (k-(i+1))+1 by omega,
    Nat.choose_succ_succ', Nat.cast_add]
  ring

private theorem expand {H : ℕ} (C : ℕ → ℕ → ZMod p)
    (alt : ∀ i, i+i ≤ H → C i i = 0)
    (step : ∀ i j, i+j+1 ≤ H → C i j = C (i+1) j + C i (j+1))
    (i j : ℕ) (hle : i ≤ j) (hh : i+j ≤ H) :
    (-1 : ZMod p)^i * C i j =
      ∑ k ∈ Finset.range (H+1), coeff p i j k * C k (k+1) := by
  by_cases heq : i = j
  · subst j
    rw [alt i hh, mul_zero]
    symm
    exact Finset.sum_eq_zero fun k _ => by
      rw [coeff, ite_eq_right (show ¬(i ≤ k ∧ k < i) by omega), zero_mul]
  by_cases hadj : j = i+1
  · subst j
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega : i < H+1))]
    · simp [coeff]
    · intro k _ hk
      rw [coeff, ite_eq_right (show ¬(i ≤ k ∧ k < i+1) by omega), zero_mul]
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hiu : i < u := by omega
  calc
    (-1 : ZMod p)^i * C i (u+1) =
        (-1 : ZMod p)^i * C i u + (-1 : ZMod p)^(i+1) * C (i+1) u := by
      rw [step i u (by omega), pow_succ]
      ring
    _ = _ := by
      rw [expand C alt step i u (by omega) (by omega),
        expand C alt step (i+1) u hiu (by omega), ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [coeff_step hiu, add_mul]
termination_by j-i
decreasing_by all_goals omega

private theorem coeff_nonzero {H k : ℕ} (hh : H < p) (hk : 2*k+1 ≤ H) :
    coeff p 0 H k ≠ 0 := by
  rw [coeff, ite_eq_left (show 0 ≤ k ∧ k < H by omega)]
  apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  rw [Ne, ZMod.natCast_eq_zero_iff]
  have hp : p.Prime := Fact.out
  exact hp.coprime_iff_not_dvd.mp
    (hp.coprime_choose_of_lt (by omega : H-1-k < p) (by omega : k-0 ≤ H-1-k))

private theorem coeff_ratio {H i k : ℕ} (hik : i < k) (hkh : 2*k+1 ≤ H) :
    ((↑(H-1) : ZMod p) - k - i) * coeff p (i+1) (H-(i+1)) k =
      ((k : ZMod p) - i) * coeff p i (H-i) k := by
  rw [coeff, ite_eq_left (show i+1 ≤ k ∧ k < H-(i+1) by omega),
    coeff, ite_eq_left (show i ≤ k ∧ k < H-i by omega)]
  have hc := congrArg (fun n : ℕ => (n : ZMod p))
    (Nat.add_one_mul_choose_eq (H-(i+1)-1-k) (k-(i+1)))
  rw [show H-(i+1)-1-k+1 = H-i-1-k by omega,
      show k-(i+1)+1 = k-i by omega, Nat.cast_mul, Nat.cast_mul] at hc
  rw [← Nat.cast_sub (by omega : k ≤ H-1),
    ← Nat.cast_sub (by omega : i ≤ H-1-k),
    show H-1-k-i = H-i-1-k by omega, ← Nat.cast_sub hik.le,
    mul_left_comm, hc]
  ring

private theorem coeff_past {i H k : ℕ} (hk : H < 2*k+1) :
    coeff p i (H-i) k = 0 := by
  unfold coeff
  split
  · rw [Nat.choose_eq_zero_of_lt (by omega : H-i-1-k < k-i), Nat.cast_zero, mul_zero]
  · rfl

end Binomial

open Binomial in
/-- On the first s rows of an antidiagonal below p, the Pascal recurrence
cannot give zero throughout if the adjacent coefficients have nonempty
support of size at most s, entirely at indices at least s. -/
theorem pascal_false {p s H : ℕ} [Fact p.Prime] (hs : 0 < s) (hh : H < p)
    (C : ℕ → ℕ → ZMod p) (alt : ∀ i, i+i ≤ H → C i i = 0)
    («rec» : ∀ i j, i+j+1 ≤ H → C i j = C (i+1) j + C i (j+1))
    (zero : ∀ i, i < s → C i (H-i) = 0)
    (early : ∀ k, k < s → 2*k+1 ≤ H → C k (k+1) = 0)
    (pop : ∃ k, 2*k+1 ≤ H ∧ C k (k+1) ≠ 0)
    (sparse : ((Finset.range (H+1)).filter
      (fun k => 2*k+1 ≤ H ∧ C k (k+1) ≠ 0)).card ≤ s) : False := by
  let K := (Finset.range (H+1)).filter (fun k => 2*k+1 ≤ H ∧ C k (k+1) ≠ 0)
  obtain ⟨r, hr, hr'⟩ := pop
  have hsr : s ≤ r := le_of_not_gt fun h => hr' (early r h hr)
  have hn : K.Nonempty := ⟨r, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), hr, hr'⟩⟩
  have bound (k : ℕ) (hk : k ∈ K) : s ≤ k ∧ 2*k+1 ≤ H ∧ C k (k+1) ≠ 0 := by
    obtain ⟨_, h, h'⟩ := Finset.mem_filter.mp hk
    exact ⟨le_of_not_gt fun hks => h' (early k hks h), h, h'⟩
  apply no_zero_rows (t := H-1) K
    (fun i k => coeff p i (H-i) k * C k (k+1)) hn sparse (by omega)
  · intro k hk
    have := bound k hk
    omega
  · intro k hk
    have := bound k hk
    rw [Nat.sub_zero]
    exact mul_ne_zero (coeff_nonzero hh this.2.1) this.2.2
  · intro i hi k hk
    have := bound k hk
    rw [← mul_assoc, coeff_ratio (by omega : i < k) this.2.1, mul_assoc]
  · intro i hi
    have hexp := expand C alt «rec» i (H-i) (by omega) (by omega)
    rw [zero i hi, mul_zero] at hexp
    apply Eq.trans _ hexp.symm
    unfold K
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    split
    · rfl
    · rename_i hk
      by_cases hkh : 2*k+1 ≤ H
      · have hz : C k (k+1) = 0 := by
          by_contra hne
          exact hk ⟨hkh, hne⟩
        rw [hz, mul_zero]
      · rw [coeff_past (by omega : H < 2*k+1), zero_mul]

end K1845
