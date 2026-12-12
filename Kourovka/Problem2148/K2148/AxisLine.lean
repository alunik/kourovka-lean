import K2148.AxisMetric

/-! A periodic sequence with long steps and small turns follows its chords. -/
namespace K2148.Cay.AxisMetric

variable {G : Type} [Group G] {X : Cay G} {D L : ℕ} {p : ℤ → G}

structure Line (X : Cay G) (D L : ℕ) (p : ℤ → G) : Prop where
  large : 4 * err D < L
  step : ∀ i, X.d (p i) (p (i+1)) = L
  turn : ∀ i, excess X (p i) (p (i-1)) (p (i+1)) ≤ err D

namespace Line

theorem reverse (h : Line X D L p) : Line X D L (fun i => p (-i)) := by
  refine ⟨h.large, fun i => ?_, fun i => ?_⟩
  · rw [X.symm, ← h.step (-(i+1)), show -(i+1)+1 = -i by omega]
  · rw [excess_symm, show -(i+1) = -i-1 by omega, show -(i-1) = -i+1 by omega]
    exact h.turn (-i)

theorem forward (h : Line X D L p) (ht : X.Thin D) {i j : ℤ} (hij : i < j) :
    excess X (p j) (p i) (p (j+1)) ≤ 2 * err D := by
  suffices ∀ n : ℕ, ∀ j : ℤ, i < j → j ≤ i + n →
      excess X (p j) (p i) (p (j+1)) ≤ 2 * err D from
    this (j-i).toNat j hij (by omega)
  intro n
  induction n with
  | zero => intro j h₁ h₂; omega
  | succ n ih =>
    intro j h₁ h₂
    by_cases he : i = j-1
    · rw [he]
      have := h.turn j
      omega
    have hp := ih (j-1) (by omega) (by omega)
    rw [show j-1+1 = j by omega] at hp
    have hprev := excess_eq X (p (j-1)) (p i) (p j)
    have hnext := excess_eq X (p j) (p (j-1)) (p i)
    rw [X.symm (p (j-1)) (p i), X.symm (p i) (p j)] at hprev
    rw [X.symm (p j) (p (j-1)), X.symm (p (j-1)) (p i)] at hnext
    have hs := h.step (j-1)
    rw [show j-1+1 = j by omega] at hs
    have hb := h.large
    have hq := product ht (p j) (p (j-1)) (p (j+1)) (p i)
    have := h.turn j
    omega

theorem growth (h : Line X D L p) (ht : X.Thin D) {i j : ℤ} (hij : i ≤ j) :
    j - i ≤ (X.d (p i) (p j) : ℤ) := by
  suffices ∀ n : ℕ, ∀ j : ℤ, i ≤ j → j ≤ i + n →
      j - i ≤ (X.d (p i) (p j) : ℤ) from
    this (j-i).toNat j hij (by omega)
  intro n
  induction n with
  | zero => intro j h₁ h₂; omega
  | succ n ih =>
    intro j h₁ h₂
    have hb := h.large
    by_cases he : j ≤ i+1
    · have := h.step i
      rcases show j = i ∨ j = i+1 by omega with he | he <;> rw [he] <;> omega
    have hp := ih (j-1) (by omega) (by omega)
    have hq := h.forward ht (show i < j-1 by omega)
    have hs := h.step (j-1)
    rw [show j-1+1 = j by omega] at hq hs
    have hr := excess_eq X (p (j-1)) (p i) (p j)
    rw [X.symm (p (j-1)) (p i)] at hr
    omega

theorem chord (h : Line X D L p) (ht : X.Thin D) {i j k : ℤ} (hij : i ≤ j) (hjk : j ≤ k) :
    excess X (p j) (p i) (p k) ≤ 3 * err D := by
  rcases hij.eq_or_lt with he | hij
  · rw [he]
    simp [excess, X.self]
  rcases show k ≤ j+1 ∨ j+1 < k by omega with he | hlt
  · rcases show k = j ∨ k = j+1 by omega with he | he
    · rw [he]
      simp [excess, X.self, X.symm (p i) (p j)]
    · rw [he]
      have := h.forward ht hij
      omega
  have hr := h.reverse.forward ht (show -k < -(j+1) by omega)
  simp only [neg_neg, show -(-(j+1)+1) = j by omega] at hr
  have hp := excess_eq X (p (j+1)) (p k) (p j)
  have hq := excess_eq X (p j) (p k) (p (j+1))
  rw [X.symm (p (j+1)) (p k), X.symm (p (j+1)) (p j), X.symm (p k) (p j)] at hp
  have := h.step j
  have := h.large
  have := h.forward ht hij
  have := product ht (p j) (p i) (p (j+1)) (p k)
  omega

private theorem intermediate (h : Line X D L p) {i j : ℤ} (hij : i ≤ j)
    {r : ℕ} (hr : r ≤ X.d (p i) (p j)) :
    ∃ k : ℤ, i ≤ k ∧ k ≤ j ∧ r ≤ X.d (p i) (p k) ∧ X.d (p i) (p k) ≤ r + L := by
  suffices ∀ n : ℕ, ∀ j : ℤ, i ≤ j → j ≤ i + n → r ≤ X.d (p i) (p j) →
      ∃ k : ℤ, i ≤ k ∧ k ≤ j ∧ r ≤ X.d (p i) (p k) ∧ X.d (p i) (p k) ≤ r + L from
    this (j-i).toNat j hij (by omega) hr
  intro n
  induction n with
  | zero =>
    intro j h₁ h₂ h₃
    have hj : j = i := by omega
    refine ⟨j, h₁, le_rfl, h₃, ?_⟩
    rw [hj, X.self]; omega
  | succ n ih =>
    intro j h₁ h₂ h₃
    by_cases he : X.d (p i) (p j) ≤ r + L
    · exact ⟨j,h₁,le_rfl,h₃,he⟩
    have hlt : i < j := by
      rcases h₁.eq_or_lt with heq | heq
      · rw [heq, X.self] at he
        omega
      exact heq
    have hs := h.step (j-1)
    rw [show j-1+1 = j by omega] at hs
    have ht := X.tri (p i) (p (j-1)) (p j)
    obtain ⟨k,hk,hkj,hd⟩ := ih (j-1) (by omega) (by omega) (by omega)
    exact ⟨k,hk,by omega,hd⟩

private theorem track_forward (h : Line X D L p) (ht : X.Thin D)
    {i j : ℤ} (hij : i ≤ j) {z : G} {r : ℕ} (hr : excess X z (p i) (p j) ≤ r) :
    ∃ k : ℤ, X.d z (p k) ≤ r + L + 4 * err D := by
  have h₁ := excess_eq X z (p i) (p j)
  rw [X.symm z (p i), X.symm z (p j)] at h₁
  by_cases hle : X.d (p i) z ≤ X.d (p i) (p j)
  · obtain ⟨k,hik,hkj,hlo,hhi⟩ := h.intermediate hij hle
    have hh := h.chord ht hik hkj
    have hc := excess_eq X (p k) (p i) (p j)
    rw [X.symm (p k) (p i), X.symm (p k) (p j)] at hc
    have := four ht (p i) (p j) z (p k)
    exact ⟨k, by omega⟩
  · exact ⟨j, by rw [X.symm]; omega⟩

theorem track (h : Line X D L p) (ht : X.Thin D)
    {i j : ℤ} {z : G} {r : ℕ} (hr : excess X z (p i) (p j) ≤ r) :
    ∃ k : ℤ, X.d z (p k) ≤ r + L + 4 * err D := by
  rcases le_total i j with hij | hji
  · exact h.track_forward ht hij hr
  · rw [excess_symm] at hr
    exact h.track_forward ht hji hr

end Line

end K2148.Cay.AxisMetric
