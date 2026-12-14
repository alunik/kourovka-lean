import K1417.Statement
import Mathlib.Algebra.Group.Int.TypeTags

/-! Positive words for the two lifts, the payloads, and the inverse letters. -/

namespace K1417
variable {G : Type} [Group G]

private def Tword (j : ℕ) : List Letter := [(j, false), (j, true)]
private def Yword (j : ℕ) : List Letter := Tword j ++ Tword j ++ [(j, false)]
private def Iword (j k : ℕ) : List Letter := Tword j ++ [(j, false)] ++ Yword k

private theorem joinValue (a : Letter → G) (v w : List Letter) :
    value a (v ++ w) = value a v * value a w := by
  simp [value]

private theorem Avalue (s c : ℕ → G) (j : ℕ) :
    value (letters s c) [(j, false)] = (s j ^ 2)⁻¹ * c j := by
  simp [value, letters]

private theorem Tvalue (s c : ℕ → G) (j : ℕ) :
    value (letters s c) (Tword j) = s j := by
  simp only [value, Tword, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, letters]
  group

private theorem Yvalue (s c : ℕ → G) (j : ℕ) :
    value (letters s c) (Yword j) = c j := by
  rw [Yword, joinValue, joinValue, Tvalue, Avalue]
  group

private theorem Ivalue (s c : ℕ → G) (j k : ℕ) (hk : c k = (c j)⁻¹) :
    value (letters s c) (Iword j k) = (s j)⁻¹ := by
  rw [Iword, joinValue, joinValue, Tvalue, Avalue, Yvalue, hk]
  group

private theorem essentialLetters (χ : ℕ → G →* Multiplicative ℤ) (s c : ℕ → G)
    (hs : ∀ i j, χ (i+2) (s j) = if i = j then Multiplicative.ofAdd 1 else 1)
    (hzero : ∀ i j, χ (i+2) (c j) = 1) : Essential (letters s c) := by
  have hA (i j : ℕ) : (χ (i+2) (letters s c (j,false))).toAdd =
      if i = j then (-2 : ℤ) else 0 := by
    by_cases h : i = j <;> simp [letters, hs, hzero, h]
  have hB (i j : ℕ) : (χ (i+2) (letters s c (j,true))).toAdd =
      if i = j then (3 : ℤ) else 0 := by
    by_cases h : i = j <;> simp [letters, hs, hzero, h]
  rintro ⟨i, b⟩
  cases b
  · refine ⟨3, χ (i+2), Or.inr rfl, ?_, ?_⟩
    · rw [hA, ite_eq_left rfl]
      decide
    · rintro ⟨j, d⟩ h
      by_cases hij : i = j
      · subst j
        cases d
        · exact (h rfl).elim
        · rw [hB, ite_eq_left rfl]
          decide
      · cases d <;> simp [hA, hB, hij]
  · refine ⟨2, χ (i+2), Or.inl rfl, ?_, ?_⟩
    · rw [hB, ite_eq_left rfl]
      decide
    · rintro ⟨j, d⟩ h
      by_cases hij : i = j
      · subst j
        cases d
        · rw [hA, ite_eq_left rfl]
          decide
        · exact (h rfl).elim
      · cases d <;> simp [hA, hB, hij]

private theorem invPayload (χ : ℕ → G →* Multiplicative ℤ) (c : ℕ → G)
    (hc : Set.range c = payloads χ) (j : ℕ) : ∃ k, c k = (c j)⁻¹ := by
  have hj : c j ∈ payloads χ := by rw [← hc]; exact Set.mem_range_self j
  change (c j)⁻¹ ∈ Set.range c
  rw [hc]
  refine ⟨fun i => by rw [map_inv, hj.1 i, inv_one], ?_⟩
  simpa only [map_inv, inv_eq_one] using hj.2

private theorem splitPayload (χ : ℕ → G →* Multiplicative ℤ) (t c : ℕ → G)
    (unit : ∀ i j, χ i (t j) = if i = j then Multiplicative.ofAdd 1 else 1)
    (hc : Set.range c = payloads χ) (g : G) (hg : ∀ i, χ (i+2) g = 1) :
    ∃ j k, c j * c k = g := by
  let d := t 0 ^ (χ 0 g).toAdd
  have hd (i : ℕ) (h : i ≠ 0) : χ i d = 1 := by
    simp [d, unit, h]
  have hd0 : χ 0 d = χ 0 g := by
    dsimp only [d]
    rw [map_zpow, unit, ite_eq_left rfl, ← Int.ofAdd_mul, Int.one_mul]
    rfl
  have h₁ : d ∈ Set.range c := by
    rw [hc]
    exact ⟨fun i => hd (i+2) (by omega), Or.inr (hd 1 (by decide))⟩
  have h₂ : d⁻¹ * g ∈ Set.range c := by
    rw [hc]
    refine ⟨fun i => ?_, Or.inl ?_⟩
    · rw [map_mul, map_inv, hd _ (by omega), hg, inv_one, one_mul]
    · rw [map_mul, map_inv, hd0, inv_mul_cancel]
  obtain ⟨j, hj⟩ := h₁
  obtain ⟨k, hk⟩ := h₂
  exact ⟨j, k, by rw [hj, hk, mul_inv_cancel_left]⟩

/-- Simultaneous coordinate separation and positive recovery with explicit bounds. -/
theorem words {G : Type} [Group G] (χ : ℕ → G →* Multiplicative ℤ) (t c : ℕ → G)
    (unit : ∀ i j, χ i (t j) = if i = j then Multiplicative.ofAdd 1 else 1)
    (hc : Set.range c = payloads χ) :
    let s := fun j : ℕ => t (j+2)
    let a := letters s c
    Essential a ∧
    (∀ l, ∃ w : List Letter, w.length ≤ 9 ∧ value a w = (a l)⁻¹) ∧
    (∀ j, value a [(j,false),(j,true)] = s j) ∧
    (∀ j, ∃ w : List Letter, w.length ≤ 8 ∧ value a w = (s j)⁻¹) ∧
    (∀ g, (∀ i, χ (i+2) g = 1) → ∃ w : List Letter, w.length ≤ 10 ∧ value a w = g) := by
  intro s a
  refine ⟨essentialLetters χ s c ?_ ?_, ?_, Tvalue s c, ?_, ?_⟩
  · intro i j
    simp [s, unit]
  · intro i j
    have hj : c j ∈ payloads χ := by rw [← hc]; exact Set.mem_range_self j
    exact hj.1 i
  · rintro ⟨j, b⟩
    obtain ⟨k, hk⟩ := invPayload χ c hc j
    dsimp only [a]
    cases b
    · refine ⟨Yword k ++ Tword j ++ Tword j, le_rfl, ?_⟩
      rw [joinValue, joinValue, Yvalue, Tvalue, hk, letters]
      simp [pow_two, mul_assoc]
    · refine ⟨Iword j k ++ [(j,false)], le_rfl, ?_⟩
      rw [joinValue, Ivalue s c j k hk, Avalue, letters]
      group
  · intro j
    obtain ⟨k, hk⟩ := invPayload χ c hc j
    exact ⟨Iword j k, le_rfl, Ivalue s c j k hk⟩
  · intro g hg
    obtain ⟨j, k, hjk⟩ := splitPayload χ t c unit hc g hg
    refine ⟨Yword j ++ Yword k, le_rfl, ?_⟩
    dsimp only [a]
    rw [joinValue, Yvalue, Yvalue, hjk]

end K1417
