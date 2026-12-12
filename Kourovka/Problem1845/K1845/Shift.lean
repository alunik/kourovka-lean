import K1845.Filter

/-! Depth bounds in a truncated lower central series. -/
namespace K1845
open Subgroup
variable {G : Type*} [Group G]

/-- A lower bound for all self-commutators extends to mixed commutators. -/
theorem mixed {a c t : ℕ} (ha : 2 ≤ a)
    (hb : ∀ k, a ≤ k → ⁅L G k,L G k⁆ ≤ L G (min t (2*k+1+c)))
    (i j : ℕ) (hi : a ≤ i) (hj : a ≤ j) : ⁅L G i,L G j⁆ ≤ L G (min t (i+j+c)) := by
  wlog hij : i ≤ j generalizing i j
  · rw [commutator_comm, Nat.add_comm i j]
    exact this j i hj hi (by omega)
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    by_cases ej : i = j+1
    · subst i
      exact (hb _ hi).trans (antiL (by omega))
    by_cases e : i = j
    · subst j
      exact (commutator_mono_right (antiL (Nat.le_succ i))).trans
        ((hb i hi).trans (antiL (by omega)))
    have h₁ : a ≤ j := by omega
    have h₂ : 1 ≤ j := by omega
    rw [L_step h₂, commutator_comm]
    apply rotate
    · rw [commutator_comm ⊤, ← L_step (by omega : 1 ≤ i)]
      exact (ih (i+1) (by omega) h₁ (by omega)).trans (antiL (by omega))
    · by_cases ht : t = 0
      · subst t
        simp [L]
      have h1 : 1 ≤ min t (i+j+c) := by omega
      exact (commutator_mono_left (ih i hi h₁ (by omega))).trans
        ((L_step h1).ge.trans (antiL (by omega)))

theorem force_zero {a r m c t : ℕ} (hm : m = 2*r+1+c)
    (hr : a ≤ r) (hrm : ⁅L G r,L G (r+1)⁆ = L G m)
    (hb : ∀ i j, a ≤ i → a ≤ j → ⁅L G i,L G j⁆ ≤ L G (min (t+1) (i+j+c)))
    (he : ∀ i j, a ≤ i → a ≤ j → ⁅L G i,L G j⁆ ≤ L G (min m (i+j+(c+1))))
    {i : ℕ} (hi : a ≤ i) (hir : i < r) (ht : i+m+c ≤ t) :
    ⁅L G i,L G m⁆ ≤ L G (i+m+c+1) := by
  rw [← hrm, commutator_comm]
  apply rotate
  · rw [commutator_comm (L G (r+1))]
    have H := he i (r+1) hi (by omega)
    exact (commutator_mono_left H).trans
      ((hb _ r (by omega) hr).trans (antiL (by omega)))
  · have H := he i r hi hr
    exact (commutator_mono_left H).trans
      ((hb _ (r+1) (by omega) (by omega)).trans (antiL (by omega)))

end K1845
