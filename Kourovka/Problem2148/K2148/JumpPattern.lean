import K2148.Walk

/-! Three distinguishable long coset steps in periodic order. -/
namespace K2148.Cay

variable {G : Type} [Group G]

structure JumpPattern (X Y : Cay G) (H : Subgroup G) (K : ℕ) (w : G) where
  L : ℕ
  threshold : ℕ
  T : ℕ → ℕ
  pos : 0 < L
  long : ∀ i < 3, threshold + 100*K < T i
  gap : ∀ i < 3, ∀ j < 3, i ≠ j → T i + 100*K < T j ∨ T j + 100*K < T i
  path : ∀ n : ℕ, ∃ q, Y.Geo q (3*L*n) ∧ q 0 = 1 ∧ q (3*L*n) = w^n ∧
    ∀ i < 3*L*n, if i%L = 0 then
      X.d (q i) (q (i+1)) = T (i/L%3) ∧
      (QuotientGroup.mk (q i) : G ⧸ H) = QuotientGroup.mk (q (i+1))
    else X.d (q i) (q (i+1)) ≤ threshold

end K2148.Cay
