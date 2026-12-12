import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith

/-!
# Additive functionals dominated by a relation

Use Zorn's lemma to enlarge a relation of upper bounds. A zero-cost pair
of opposite bounds can be inserted at every point, since all lower slopes
are bounded above by every upper slope. No division in the domain is needed.
-/

namespace K2148

variable {V : Type} [AddCommGroup V]

namespace IntegerHB

/-- Feasible upper bounds whose domain is closed under negation. -/
private structure Valid (P : V → ℝ → Prop) : Prop where
  zero : P 0 0
  add : ∀ {x y a b}, P x a → P y b → P (x + y) (a + b)
  nonneg : ∀ {a}, P 0 a → 0 ≤ a
  rev : ∀ {x a}, P x a → ∃ b, P (-x) b

variable {P : V → ℝ → Prop}

private theorem maximal (hP : Valid P) :
    ∃ M : V → ℝ → Prop, P ≤ M ∧ Valid M ∧ ∀ Q, Valid Q → M ≤ Q → Q ≤ M := by
  have upper : ∀ c ⊆ {M : V → ℝ → Prop | Valid M}, IsChain (· ≤ ·) c →
      ∀ A ∈ c, ∃ U ∈ {M : V → ℝ → Prop | Valid M}, ∀ M ∈ c, M ≤ U := by
    intro c hc chain A hA
    refine ⟨fun x a => ∃ M ∈ c, M x a, ?_, fun M hM x a h => ⟨M, hM, h⟩⟩
    refine ⟨⟨A, hA, (show Valid A from hc hA).zero⟩, ?_, ?_, ?_⟩
    · rintro x y a b ⟨M, hM, hx⟩ ⟨N, hN, hy⟩
      obtain ⟨L, hL, hML, hNL⟩ := chain.directedOn M hM N hN
      exact ⟨L, hL, (show Valid L from hc hL).add (hML x a hx) (hNL y b hy)⟩
    · rintro a ⟨M, hM, h⟩
      exact (show Valid M from hc hM).nonneg h
    · rintro x a ⟨M, hM, h⟩
      obtain ⟨b, hb⟩ := (show Valid M from hc hM).rev h
      exact ⟨b, M, hM, hb⟩
  obtain ⟨M, hPM, hM⟩ := zorn_le_nonempty₀ _ upper P hP
  exact ⟨M, hPM, hM.1, fun _ hQ hMQ => hM.2 hQ hMQ⟩

private theorem Valid.multiple (h : Valid P) {x : V} {a : ℝ} (hx : P x a) (n : ℕ) :
    P (n • x) ((n : ℝ) * a) := by
  induction n with
  | zero => simpa using h.zero
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact h.add ih hx

/-- Cross multiplication converts two opposite bounds into a bound at zero. -/
private theorem Valid.compare (h : Valid P) {x : V} {m n : ℕ} {a b : ℝ}
    (hm : 0 < m) (hn : 0 < n) (ha : P (m • x) a) (hb : P (-(n • x)) b) :
    -b / n ≤ a / m := by
  have he : n • (m • x) + m • (-(n • x)) = 0 := by
    simp [← mul_nsmul, Nat.mul_comm m n]
  have hh := h.add (h.multiple ha n) (h.multiple hb m)
  rw [he] at hh
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hm)).mpr
  linarith only [h.nonneg hh]

/-- The admissible slopes form a nonempty interval. In the absence of any
positive-multiple bound, reversal rules out all negative-multiple bounds too. -/
private theorem Valid.slope (h : Valid P) (x : V) :
    ∃ c : ℝ, ∀ (k : ℤ) (a : ℝ), P (k • x) a → (k : ℝ) * c ≤ a := by
  let U : Set ℝ := {t | ∃ (n : ℕ) (a : ℝ), 0 < n ∧ P (n • x) a ∧ t = a / n}
  have lower {m : ℕ} {b : ℝ} (hm : 0 < m) (hb : P (-(m • x)) b) :
      ∀ t ∈ U, -b / m ≤ t := by
    rintro _ ⟨n, a, hn, ha, rfl⟩
    exact h.compare hn hm ha hb
  have pos : ∀ t ∈ U, sInf U ≤ t := by
    rintro t ht
    obtain ⟨n, a, hn, ha, he⟩ := ht
    obtain ⟨b, hb⟩ := h.rev ha
    exact csInf_le ⟨-b / n, lower hn hb⟩ (show t ∈ U from ⟨n, a, hn, ha, he⟩)
  have neg {m : ℕ} {b : ℝ} (hm : 0 < m) (hb : P (-(m • x)) b) :
      -b / m ≤ sInf U := by
    obtain ⟨a, ha⟩ := h.rev hb
    rw [neg_neg] at ha
    exact le_csInf ⟨a / m, m, a, hm, ha, rfl⟩ (lower hm hb)
  refine ⟨sInf U, ?_⟩
  intro k a hk
  cases k with
  | ofNat n =>
    change P ((n : ℤ) • x) a at hk
    rw [natCast_zsmul] at hk
    change ((n : ℤ) : ℝ) * sInf U ≤ a
    rw [Int.cast_natCast]
    by_cases hn : n = 0
    · subst n
      simpa using h.nonneg (by simpa using hk : P 0 a)
    rw [mul_comm]
    exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mp
      (pos (a / n) ⟨n, a, Nat.pos_of_ne_zero hn, hk, rfl⟩)
  | negSucc n =>
    rw [negSucc_zsmul] at hk
    have ht := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos n))).mp
      (neg (Nat.succ_pos n) hk)
    rw [Int.negSucc_eq, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one]
    rw [Nat.cast_succ] at ht
    linarith only [ht]

private theorem exact_pair (h : Valid P) (hmax : ∀ Q, Valid Q → P ≤ Q → Q ≤ P)
    (x : V) : ∃ c, P x c ∧ P (-x) (-c) := by
  obtain ⟨c, hc⟩ := h.slope x
  let Q : V → ℝ → Prop := fun y a => ∃ k : ℤ, P (y + k • x) (a + (k : ℝ) * c)
  have hle : P ≤ Q := by
    intro y a ha
    exact ⟨0, by simpa using ha⟩
  have hQ : Valid Q := by
    refine ⟨hle _ _ h.zero, ?_, ?_, ?_⟩
    · rintro y z a b ⟨i, hi⟩ ⟨j, hj⟩
      refine ⟨i + j, ?_⟩
      rw [add_zsmul, Int.cast_add, add_mul, add_add_add_comm y z, add_add_add_comm a b]
      exact h.add hi hj
    · rintro a ⟨i, hi⟩
      rw [zero_add] at hi
      exact le_of_add_le_add_right (by simpa using hc i _ hi : 0 + (i : ℝ)*c ≤ a + (i : ℝ)*c)
    · rintro y a ⟨i, hi⟩
      obtain ⟨b, hb⟩ := h.rev hi
      refine ⟨b + (i : ℝ) * c, -i, ?_⟩
      simpa [neg_add, add_assoc, add_comm, add_left_comm] using hb
  have back := hmax Q hQ hle
  refine ⟨c, back _ _ ⟨-1, ?_⟩, back _ _ ⟨1, ?_⟩⟩
  · simpa using h.zero
  · simpa using h.zero

private theorem Valid.bound (h : Valid P) {x : V} {a b : ℝ}
    (ha : P x a) (hb : P (-x) (-b)) : b ≤ a := by
  have hz := h.add ha hb
  rw [add_neg_cancel, ← sub_eq_add_neg] at hz
  exact sub_nonneg.mp (h.nonneg hz)

end IntegerHB

open IntegerHB in
/-- An additive real functional dominated by every specified bound on an
abelian group. The cost in the reverse direction can be unrelated. -/
theorem integerHB (R : V → ℝ → Prop) (zero : R 0 0)
    (add : ∀ {x y a b}, R x a → R y b → R (x + y) (a + b))
    (nonneg : ∀ {a}, R 0 a → 0 ≤ a)
    (rev : ∀ {x a}, R x a → ∃ b, R (-x) b) :
    ∃ q : V →+ ℝ, ∀ {x a}, R x a → q x ≤ a := by
  obtain ⟨P, hRP, h, hmax⟩ := maximal (P := R) ⟨zero, add, nonneg, rev⟩
  choose q hq hr using exact_pair h hmax
  have qadd (x y : V) : q (x + y) = q x + q y := by
    apply le_antisymm
    · exact h.bound (h.add (hq x) (hq y)) (hr (x + y))
    · apply h.bound (hq (x + y))
      simpa [neg_add, add_comm] using h.add (hr x) (hr y)
  have qzero : q 0 = 0 := by
    have ht := qadd 0 0
    rw [zero_add] at ht
    linarith
  exact ⟨⟨⟨q, qzero⟩, qadd⟩, fun {x a} ha => h.bound (hRP _ _ ha) (hr x)⟩

end K2148
