import K2148.Metric

/-!
# Separating cosets and forced geodesic crossings
-/

namespace K2148.Cay

variable {G : Type} [Group G] (X Y : Cay G) {H : Subgroup G}

/-- Large separation of nearest points forces the coset on every geodesic.
The vertex condition says where that crossing begins. -/
def Forced (H : Subgroup G) (K : ℕ) : Prop :=
  ∀ (U : G ⧸ H) (a b x y : G), Y.Nearest a U x → Y.Nearest b U y →
    K < X.d x y → Y.Cross U a b ∧
      ∀ z, Y.Between a b z → Y.d a z = Y.dist a U → At U z

/-- Mark a nonconstant side inside a coset, or one with some pair of
nearest representatives separated by more than twice the isolation bound. -/
def Separator (K : ℕ) (a b : G) (U : G ⧸ H) : Prop :=
  (a ≠ b ∧ At U a ∧ At U b) ∨
    ∃ x y, Y.Nearest a U x ∧ Y.Nearest b U y ∧ 2 * K < X.d x y

/-- Two marks at the corner `a` cancel if their other nearest-point sets
agree and the opposite side carries no mark for this coset. -/
def Cancels (K : ℕ) (a b c : G) (U : G ⧸ H) : Prop :=
  X.Separator Y K a b U ∧ X.Separator Y K a c U ∧ ¬ X.Separator Y K b c U ∧
    ∀ y, Y.Nearest b U y ↔ Y.Nearest c U y

end K2148.Cay
