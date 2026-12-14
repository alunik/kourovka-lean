import K814.Noetherian

namespace K814

structure Indexing {G : Type} [Group G] (r : G → G → Prop) (n : ℕ) (w : G → ℕ) : Prop where
  level : ∀ x y, r x y ↔ w x ≤ w y
  bounded : ∀ x, w x ≤ n
  zero : ∀ x, w x = 0 ↔ x = 1

end K814
