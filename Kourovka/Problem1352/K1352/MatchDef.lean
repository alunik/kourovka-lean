import K1352.Forest

namespace K1352.Forest
variable {I X : Type} {T : I → Theory}

/-- The partner for each color other than j exchanges exits and entries.
The exchanged pair is ordered in opposite directions before and after β. -/
structure Matching (F : Forest T X) (β : X → X) (j : I) where
  partner : I → F.Unary → F.Unary
  invol : ∀ i u, partner i (partner i u) = u
  forward : ∀ i, i ≠ j → ∀ u, F.root u.val = some i → F.root (β u.val) ≠ some i →
    F.root (partner i u).val ≠ some i ∧ F.root (β (partner i u).val) = some i ∧
      F.ht (partner i u).val < F.ht u.val
  backward : ∀ i, i ≠ j → ∀ u, F.root u.val ≠ some i → F.root (β u.val) = some i →
    F.root (partner i u).val = some i ∧ F.root (β (partner i u).val) ≠ some i ∧
      F.ht (β (partner i u).val) < F.ht (β u.val)

end K1352.Forest
