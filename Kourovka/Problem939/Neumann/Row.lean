import Neumann.RowAux
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-! Matching two sides of a partition while respecting selected ideal levels. -/

namespace Neumann

open Function Set

/-- At each agreed level a subset of the source is small exactly when its image is.
When both sets are small the condition is automatic, so a highest agreed positive
level suffices. We implement this search by induction on the bound. -/
private theorem row_side (b : ℕ) (X Y : Set ℕ) (hy : Y.Infinite) :
    ∃ f : ℕ → ℕ, Injective f ∧ (∀ x, f x ∈ Y) ∧
      ∀ j ≤ b, (small j X ↔ small j Y) → ∀ S ⊆ X, small j (f '' S) ↔ small j S := by
  induction b with
  | zero =>
    obtain ⟨f, hi, hm, hp⟩ := row_copy (k := 0) (X := Y) hy
    exact ⟨f, hi, hm, fun j hj _ S _ => hp j hj S⟩
  | succ b ih =>
    by_cases h : small (b+1) Y
    · obtain ⟨f, hi, hm, hp⟩ := ih
      refine ⟨f, hi, hm, ?_⟩
      intro j hj he S hs
      rcases Nat.eq_or_lt_of_le hj with rfl | hj'
      · exact iff_of_true (small_sub (by rintro _ ⟨a, _, rfl⟩; exact hm a) h)
          (small_sub hs (he.mpr h))
      · exact hp j (Nat.le_of_lt_succ hj') he S hs
    · obtain ⟨f, hi, hm, hp⟩ := row_copy h
      exact ⟨f, hi, hm, fun j hj _ S _ => hp j hj S⟩

private theorem row_direction (b : ℕ) (X Y : Set ℕ)
    (hy : Y.Infinite) (hd : Yᶜ.Infinite) :
    ∃ f : ℕ → ℕ, Injective f ∧ (∀ x, f x ∈ Y ↔ x ∈ X) ∧
      ∀ j ≤ b, (small j X ↔ small j Y) → (small j Xᶜ ↔ small j Yᶜ) →
      ∀ Z : Set ℕ, small j (f '' Z) ↔ small j Z := by
  classical
  obtain ⟨f, hi, hm, hp⟩ := row_side b X Y hy
  obtain ⟨g, gi, gm, gp⟩ := row_side b Xᶜ Yᶜ hd
  refine ⟨X.piecewise f g, ?_, ?_, ?_⟩
  · refine (Set.injective_piecewise_iff X).mpr ⟨hi.injOn, gi.injOn, ?_⟩
    intro x _ y _ h
    exact gm y (h ▸ hm x)
  · intro x
    by_cases hx : x ∈ X
    · rw [piecewise_eq_of_mem _ _ _ hx]
      exact iff_of_true (hm x) hx
    · rw [piecewise_eq_of_notMem _ _ _ hx]
      exact iff_of_false (gm x) hx
  · intro j hj h h' Z
    have hZ : Z = Z ∩ X ∪ Z ∩ Xᶜ := by
      rw [← inter_union_distrib_left, union_compl_self, inter_univ]
    have h1 : X.piecewise f g '' (Z ∩ X) = f '' (Z ∩ X) :=
      Set.image_congr fun _ hx => piecewise_eq_of_mem _ _ _ hx.2
    have h2 : X.piecewise f g '' (Z ∩ Xᶜ) = g '' (Z ∩ Xᶜ) :=
      Set.image_congr fun _ hx => piecewise_eq_of_notMem _ _ _ hx.2
    rw [hZ, image_union, h1, h2, small_union_iff, small_union_iff,
      hp j hj h _ inter_subset_right, gp j hj h' _ inter_subset_right]

/-- A bijection obtained by Schröder–Bernstein has graph contained in the union of
the forward graph and the reverse graph. This transfers both smallness tests. -/
private theorem row_transfer {j : ℕ} {f g p : ℕ → ℕ}
    (hf : ∀ Z : Set ℕ, small j (f '' Z) ↔ small j Z)
    (hg : ∀ Z : Set ℕ, small j (g '' Z) ↔ small j Z)
    (hp : ∀ x, p x = f x ∨ g (p x) = x) (Z : Set ℕ) :
    small j (p '' Z) ↔ small j Z := by
  constructor
  · intro h
    have h1 := (hf (f ⁻¹' (p '' Z))).mp (small_sub (image_preimage_subset _ _) h)
    apply small_sub _ (small_union h1 ((hg _).mpr h))
    intro x hx
    rcases hp x with he | he
    · exact Or.inl ⟨x, hx, he⟩
    · exact Or.inr ⟨p x, ⟨x, hx, rfl⟩, he⟩
  · intro h
    have h2 := (hg (g ⁻¹' Z)).mp (small_sub (image_preimage_subset _ _) h)
    apply small_sub _ (small_union ((hf _).mpr h) h2)
    rintro _ ⟨x, hx, rfl⟩
    rcases hp x with he | he
    · exact Or.inl ⟨x, hx, he.symm⟩
    · exact Or.inr (show g (p x) ∈ Z by rwa [he])

/-- One permutation matches the given moieties and preserves every agreed level
through the specified finite bound. -/
theorem row_match (b : ℕ) (X Y : Set ℕ) (hx : X.Infinite) (hy : Y.Infinite)
    (hc : Xᶜ.Infinite) (hd : Yᶜ.Infinite) :
    ∃ p : Equiv.Perm ℕ, p '' X = Y ∧
      ∀ j ≤ b, (small j X ↔ small j Y) → (small j Xᶜ ↔ small j Yᶜ) →
        ∀ Z : Set ℕ, small j (p '' Z) ↔ small j Z := by
  obtain ⟨f, fi, fm, fp⟩ := row_direction b X Y hy hd
  obtain ⟨g, gi, gm, gp⟩ := row_direction b Y X hx hc
  obtain ⟨p, hp, h⟩ := Embedding.schroeder_bernstein_of_rel fi gi
    (fun x y => y = f x ∨ g y = x) (fun _ => Or.inl rfl) (fun _ => Or.inr rfl)
  have hm (x : ℕ) : p x ∈ Y ↔ x ∈ X := by
    rcases h x with he | he
    · rw [he, fm]
    · exact (gm (p x)).symm.trans (by rw [he])
  refine ⟨Equiv.ofBijective p hp, ?_, ?_⟩
  · change p '' X = Y
    ext y
    constructor
    · rintro ⟨x, hx', rfl⟩
      exact (hm x).mpr hx'
    · intro hy'
      obtain ⟨x, rfl⟩ := hp.surjective y
      exact ⟨x, (hm x).mp hy', rfl⟩
  · intro j hj h1 h2 Z
    exact row_transfer (fp j hj h1 h2) (gp j hj h1.symm h2.symm) h Z

end Neumann
