import Caprace.Rates

/-!
# Shortening the two marked-edge tests

An event with a marked use admits a cut at its last such level. The
assumption on that part is a joint bound by a union of preceding tests
times a uniform bound on the remaining suffix. No independence between
distinct preceding tests is needed.
-/

noncomputable section
namespace Caprace.Shortening
open scoped Classical
open Finset Rates

abbrev Test (Ω : Type*) := ℕ → ℕ → (Ω → Prop) → Prop

variable {Ω : Type*} [Fintype Ω]
variable {d N k j : ℕ} {P T : Test Ω}

def Split (E : Ω → Prop) (N k : ℕ) (A r : ℝ)
    (X Y : ℕ → (Ω → Prop) → Prop) : Prop :=
  ∃ S : ℕ → Ω → Prop,
    uProb (fun ω => E ω ∧ ∀ t < k, ¬ S t ω) ≤ A * r^k ∧
    ∀ t < k, ∃ B : Fin N → Ω → Prop,
      (∀ i, X t (B i) ∨ Y t (B i) ∨ ∀ ω, ¬ B i ω) ∧
      uProb (fun ω => E ω ∧ S t ω ∧ ∀ u, t < u → u < k → ¬ S u ω) ≤
        uProb (fun ω => ∃ i, B i ω) * (A * r^(k-1-t))

structure System (d N : ℕ) (P T : Test Ω) : Prop where
  ret_zero : ∀ k ≤ N, ∀ E, P 0 k E → uProb E ≤ 0
  hit_zero : ∀ k ≤ N, ∀ E, T 0 k E → uProb E ≤ (q d)⁻¹ ^ k
  ret_step : ∀ j, 0 < j → j ≤ N → ∀ k ≤ N, ∀ E, P j k E →
    Split E N k (G d N) (ρ d) (P (j/2)) (T (j/2))
  hit_step : ∀ j, 0 < j → j ≤ N → ∀ k ≤ N, ∀ E, T j k E →
    Split E N k 1 (q d)⁻¹ (P (j-1)) (T (j/2))

private theorem geom_cut {r z : ℝ} (hr : 0 ≤ r) (hz : r < z) (k : ℕ) :
    (∑ t ∈ range k, z^t * r^(k-1-t)) ≤ z^k / (z-r) := by
  apply (le_div_iff₀ (sub_pos.mpr hz)).mpr
  rw [geom_sum₂_mul]
  exact sub_le_self _ (pow_nonneg hr _)

theorem Split.bound {E : Ω → Prop} {A r z W : ℝ} {X Y : ℕ → (Ω → Prop) → Prop}
    (hs : Split E N k A r X Y) (ha : 0 ≤ A) (hr : 0 ≤ r) (hz : r < z)
    (hw : 0 ≤ W)
    (hx : ∀ t < k, ∀ B, X t B → uProb B ≤ W * z^t)
    (hy : ∀ t < k, ∀ B, Y t B → uProb B ≤ W * z^t) :
    uProb E ≤ A * (1 + N * W / (z-r)) * z^k := by
  obtain ⟨S, hclean, hcut⟩ := hs
  have hz' : 0 ≤ z := hr.trans hz.le
  refine (uProb_last_le E S k).trans ?_
  calc
    _ ≤ A * z^k + ((N : ℝ) * W * A) * ∑ t ∈ range k, z^t * r^(k-1-t) := by
      refine add_le_add (hclean.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr hz.le _) ha)) ?_
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro t ht
      have ht' := mem_range.mp ht
      obtain ⟨B, hb, hcost⟩ := hcut t ht'
      have hone (i : Fin N) : uProb (B i) ≤ W * z^t := by
        rcases hb i with h|h|h
        · exact hx t ht' _ h
        · exact hy t ht' _ h
        · have he : B i = fun _ => False := funext fun ω => propext
            ⟨fun p => h ω p, False.elim⟩
          rw [he]
          simp only [uProb, ↓reduceIte, Finset.sum_const_zero, zero_div]
          positivity
      have hunion : uProb (fun ω => ∃ i, B i ω) ≤ (N : ℝ) * (W*z^t) := by
        have hm := (uProb_biUnion_le univ B).trans
          (sum_le_sum (fun i _ => hone i))
        simpa using hm
      exact hcost.trans ((mul_le_mul_of_nonneg_right hunion (by positivity)).trans_eq (by ring))
    _ ≤ A * z^k + ((N : ℝ) * W * A) * (z^k / (z-r)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (geom_cut hr hz k) (by positivity))
    _ = _ := by ring

/-- Return tests halve the word length. An inverse marked use in a target
test need only shorten by one, but then the next test is a return test. -/
theorem System.tests (hs : System d N P T) (hd : 401 ≤ d) {j : ℕ} (hj : j ≤ N) :
    (∀ k ≤ N, ∀ E, P j k E → uProb E ≤ ret d N j * σ d ^ k) ∧
    (∀ k ≤ N, ∀ E, T j k E → uProb E ≤ hit d N j * σ d ^ k) := by
  have hz := σ_pos hd
  have hq := (inv_pos.mpr (q_pos hd)).le
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj₀ : j = 0
    · subst j
      constructor
      · intro k hk E hE
        exact (hs.ret_zero k hk E hE).trans
          (mul_nonneg (zero_le_one.trans (ret_ge_one hd N 0)) (pow_nonneg hz.le k))
      · intro k hk E hE
        exact (hs.hit_zero k hk E hE).trans
          ((pow_le_pow_left₀ hq (inv_lt_σ hd).le k).trans
            (le_mul_of_one_le_left (pow_nonneg hz.le k) (hit_ge_one hd N 0)))
    have hj' := Nat.pos_of_ne_zero hj₀
    have half := ih (j/2) (by omega) (by omega)
    have prev := ih (j-1) (by omega) (by omega)
    constructor
    · intro k hk E hE
      apply le_trans _ (mul_le_mul_of_nonneg_right (Rates.ret_step hd N hj') (pow_nonneg hz.le k))
      refine (hs.ret_step j hj' hj k hk E hE).bound (G_nonneg hd N) (ρ_pos hd).le
        (ρ_lt_σ hd) (zero_le_one.trans (hit_ge_one hd N (j/2))) ?_ ?_
      · intro t ht B hb
        exact (half.1 t (by omega) B hb).trans
          (mul_le_mul_of_nonneg_right (ret_le_hit hd N _) (pow_nonneg hz.le t))
      · exact fun t ht => half.2 t (by omega)
    · intro k hk E hE
      have hb := (hs.hit_step j hj' hj k hk E hE).bound zero_le_one hq
        (inv_lt_σ hd) (zero_le_one.trans (ret_ge_one hd N j))
        (fun t ht B h => (prev.1 t (by omega) B h).trans
          (mul_le_mul_of_nonneg_right (ret_mono hd N (by omega)) (pow_nonneg hz.le t)))
        (fun t ht B h => (half.2 t (by omega) B h).trans
          (mul_le_mul_of_nonneg_right (hit_half_le hd N hj') (pow_nonneg hz.le t)))
      rw [one_mul] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (Rates.hit_step hd N j) (pow_nonneg hz.le k))

/-- The original core has a prescribed target. Its last use of the mark
leaves a preceding test of either type, of length at most N. -/
theorem System.bound (hs : System d N P T) (hd : 401 ≤ d) (hk : k ≤ N)
    {E : Ω → Prop} (ht : Split E N k 1 (q d)⁻¹ (P N) (T N)) :
    uProb E ≤ pref d N * σ d ^ k := by
  have hh := hs.tests hd (j := N) le_rfl
  have hz := σ_pos hd
  have hb := ht.bound zero_le_one (inv_pos.mpr (q_pos hd)).le (inv_lt_σ hd)
    (zero_le_one.trans (hit_ge_one hd N N))
    (fun t h B hB => (hh.1 t (by omega) B hB).trans
      (mul_le_mul_of_nonneg_right (ret_le_hit hd N N) (pow_nonneg hz.le t)))
    (fun t h => hh.2 t (by omega))
  rw [one_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (pref_step hd N) (pow_nonneg hz.le k))

end Caprace.Shortening

