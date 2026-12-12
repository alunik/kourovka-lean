import K2148.IsolationPath
import K2148.Shortcuts

namespace K2148.Cay

variable {G : Type} [Group G] {X Y : Cay G} {H : Subgroup G} {D R : ℕ}

/-- A sufficiently long projection forces a traversal of the coset by every
geodesic in the shortcut metric. -/
theorem isolation (hp : X.Proper) (ht : X.Thin D) (hc : X.Convex H R)
    (hs : X.Shortcuts Y H)
    (hm : ∀ g : G, g ∉ H → Set.Finite {h : G | h ∈ H ∧ g⁻¹ * h * g ∈ H}) :
    ∃ K : ℕ, X.Isolation Y H K := by
  obtain ⟨C, close⟩ := hs.close ht hc
  exact isolation_of_close hp ht hc hs hm close

end K2148.Cay
