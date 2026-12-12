import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.Basic

/-! The finite Fubini powers of the ideal of finite sets, all on the same row. -/

namespace Neumann

open Set

/-- Section for the standard pairing of two naturals. -/
def slice (X : Set ℕ) (a : ℕ) : Set ℕ := {b | Nat.pair a b ∈ X}

/-- At a successor level, all but finitely many sections must be small. -/
def small : ℕ → Set ℕ → Prop
  | 0, X => X.Finite
  | k+1, X => {a | ¬ small k (slice X a)}.Finite

theorem small_zero (X : Set ℕ) : small 0 X ↔ X.Finite := Iff.rfl

theorem small_succ (k : ℕ) (X : Set ℕ) :
    small (k+1) X ↔ {a | ¬ small k (slice X a)}.Finite := Iff.rfl

theorem small_sub {k : ℕ} {X Y : Set ℕ} (h : X ⊆ Y) : small k Y → small k X := by
  induction k generalizing X Y with
  | zero => exact fun hy => Set.Finite.subset hy h
  | succ k ih =>
    rw [small_succ, small_succ]
    exact fun hy => hy.subset (fun a ha hs =>
      ha (ih (fun b hb => @h (Nat.pair a b) hb) hs))

theorem small_union {k : ℕ} {X Y : Set ℕ} :
    small k X → small k Y → small k (X ∪ Y) := by
  induction k generalizing X Y with
  | zero => exact fun hx hy => Set.Finite.union hx hy
  | succ k ih =>
    simp only [small_succ]
    intro hx hy
    apply (hx.union hy).subset
    intro a ha
    by_cases h : small k (slice X a)
    · exact Or.inr (fun h' => ha (ih h h'))
    · exact Or.inl h

theorem small_union_iff {k : ℕ} {X Y : Set ℕ} :
    small k (X ∪ Y) ↔ small k X ∧ small k Y :=
  ⟨fun h => ⟨small_sub Set.subset_union_left h, small_sub Set.subset_union_right h⟩,
    fun h => small_union h.1 h.2⟩

theorem small_step {k : ℕ} {X : Set ℕ} : small k X → small (k+1) X := by
  induction k generalizing X with
  | zero =>
    rw [small_zero, small_succ]
    intro hx
    apply Set.finite_empty.subset
    intro a ha
    apply ha
    rw [small_zero]
    exact hx.preimage (show InjOn (Nat.pair a) (slice X a) from
      fun _ _ _ _ h => (Nat.pair_eq_pair.mp h).2)
  | succ k ih =>
    rw [small_succ, small_succ (k+1)]
    exact fun hx => hx.subset (fun _ ha hs => ha (ih hs))

theorem small_mono {j k : ℕ} (h : j ≤ k) {X : Set ℕ} : small j X → small k X := by
  induction h with
  | refl => exact id
  | step _ ih => exact fun hx => small_step (ih hx)

theorem small_empty (k : ℕ) : small k ∅ :=
  small_mono (Nat.zero_le k) ((small_zero _).mpr Set.finite_empty)

theorem gap (n : ℕ) : ∃ X : Set ℕ, ¬ small n X ∧ small (n+1) X := by
  induction n with
  | zero =>
    refine ⟨Set.range (Nat.pair 0), ?_, ?_⟩
    · rw [small_zero]
      exact Set.infinite_range_of_injective (fun _ _ h => (Nat.pair_eq_pair.mp h).2)
    · rw [small_succ]
      apply (Set.finite_singleton 0).subset
      intro a ha
      by_contra h
      apply ha
      have he : slice (Set.range (Nat.pair 0)) a = ∅ := by
        ext b
        simp [slice, Ne.symm (show a ≠ 0 from h)]
      rw [he]
      exact small_empty _
  | succ n ih =>
    obtain ⟨X, hx, hy⟩ := ih
    let Y := {a : ℕ | a.unpair.2 ∈ X}
    have hs (a : ℕ) : slice Y a = X := by
      ext b
      simp [slice, Y]
    refine ⟨Y, ?_, ?_⟩
    · rw [small_succ]
      exact fun h => Set.infinite_univ (α := ℕ) (h.subset (fun a _ => by
        change ¬ small n (slice Y a)
        rwa [hs]))
    · rw [small_succ (n+1)]
      exact Set.finite_empty.subset (fun a ha => ha (by rwa [hs]))

end Neumann
