import K2148.Walk

namespace K2148.Cay

variable {G : Type} [Group G]

/-- A large separation between the two nearest points forces every shortcut
geodesic to traverse an edge with both endpoints in the specified coset. -/
def Isolation (X Y : Cay G) (H : Subgroup G) (K : ℕ) : Prop :=
  ∀ (U : G ⧸ H) (a b x y : G), Y.Nearest a U x → Y.Nearest b U y →
    K < X.d x y → ∀ (p : ℕ → G) (L : ℕ), Y.Geo p L → p 0 = a → p L = b →
      ∃ i < L, At U (p i) ∧ At U (p (i + 1))

end K2148.Cay
