import K833.Basic

/-! A sufficiently accurate uniform return preserves any finite list of reciprocal cuts. -/
set_option autoImplicit false

namespace K833
universe u

private theorem below_next {G : Type u} {f : G → ℝ} (hf : Scaled f)
    {x : G} {i : ℕ} (hx : f x < level i) : f x ≤ level (i + 1) := by
  rcases hf x with h | ⟨j, h⟩
  · exact h.le.trans (level_pos _).le
  rw [h] at hx ⊢
  have hij : i < j := lt_of_not_ge fun hji => hx.not_ge (level_strict.antitone hji)
  exact level_strict.antitone hij

private theorem close_of_cuts {G : Type u} {f : G → ℝ} (hf : Scaled f)
    {n : ℕ} {ε : ℝ} (hn : level n < ε) {x y : G}
    (cuts : ∀ i : ℕ, i ≤ n → (level i ≤ f x ↔ level i ≤ f y)) :
    |f x - f y| < ε := by
  have hε := (level_pos n).trans hn
  have nonneg (u : G) : 0 ≤ f u := by
    rcases hf u with h | ⟨j, h⟩
    · exact h.ge
    · exact (level_pos j).le.trans h.ge
  have upper (u v : G) (h : ∀ i : ℕ, i ≤ n → level i ≤ f u → level i ≤ f v) :
      f u - f v < ε := by
    rcases hf u with hu | ⟨i, hu⟩
    · exact (sub_nonpos.mpr (hu.le.trans (nonneg v))).trans_lt hε
    by_cases hi : i ≤ n
    · exact (sub_nonpos.mpr (hu.le.trans (h i hi hu.ge))).trans_lt hε
    · have hsmall := hu.le.trans_lt ((level_strict (lt_of_not_ge hi)).trans hn)
      exact (sub_le_self _ (nonneg v)).trans_lt hsmall
  exact abs_sub_lt_iff.mpr ⟨upper x y (fun i hi => (cuts i hi).mp),
    upper y x (fun i hi => (cuts i hi).mpr)⟩

theorem returns_approx {G : Type u} [Group G] {a : G} {f : G → ℝ}
    (hf : Scaled f) (hr : Returns a f) : FiniteApprox a f := by
  intro ε hε
  obtain ⟨n, hn⟩ := level_small hε
  let gap (i : ℕ) := level i - level (i + 1)
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image (Finset.range (n + 1)) gap
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  obtain ⟨d, hd, ret⟩ := hr (gap j) (sub_pos.mpr (level_strict (Nat.lt_succ_self j)))
  have step (i : ℕ) (hi : i ≤ n) (y : G) :
      level i ≤ f (y * a ^ d) ↔ level i ≤ f y := by
    have h := (ret y).trans_le (hj i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
    dsimp [gap] at h
    obtain ⟨hlo, hhi⟩ := abs_lt.mp h
    constructor
    · intro hy
      by_contra! hbase
      linarith only [hhi, hy, below_next hf hbase]
    · intro hy
      by_contra! hnext
      linarith only [hlo, hy, below_next hf hnext]
  refine ⟨d, hd, fun k => ⟨k % d, Nat.mod_lt k hd, fun x => ?_⟩⟩
  apply close_of_cuts hf hn
  intro i hi
  have iter (q r : ℕ) : level i ≤ f (x * a ^ (r + d * q)) ↔ level i ≤ f (x * a ^ r) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, pow_add, ← mul_assoc]
      exact (step i hi _).trans ih
  simpa only [Nat.mod_add_div k d] using iter (k / d) (k % d)

end K833
