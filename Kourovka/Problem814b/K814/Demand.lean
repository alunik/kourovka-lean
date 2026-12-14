import K814.Closed
import K814.Ambient

namespace K814
structure Stage (H : Subgroup P) : Prop where
  ct : Countable ↥H
  free : FreeOn H
  ln : LN H

def Realized (H : Subgroup P) {n : ℕ} (N : Subgroup (FreeGroup (Fin n)))
    (T : Set (FreeGroup (Fin n) × P)) : Prop :=
  ∃ g : FreeGroup (Fin n) →* P, g.ker = N ∧ g.range ≤ H ∧ ∀ p ∈ T, g p.1 = p.2

def Ready (H : Subgroup P) : Prop :=
  ∀ n (N : Subgroup (FreeGroup (Fin n))) (T : Set (FreeGroup (Fin n) × P)),
    (∃ (G : Type) (_ : Group G) (_ : Group.IsNilpotent G) (f : FreeGroup (Fin n) →* G), f.ker = N) →
    T.Finite → (∀ p ∈ T, p.2 ∈ H) →
    (∃ K, Stage K ∧ H ≤ K ∧ Realized K N T) → Realized H N T
end K814
