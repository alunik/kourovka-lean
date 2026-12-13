import K228.Word
import Mathlib.Algebra.Order.Group.Int

noncomputable section
namespace K228

variable {X Y : Type*} [LinearOrder X] [LinearOrder Y]

/-- The first nonzero value, with default zero when there is no first position. -/
def first (f : X → ℤ) : ℤ := by
  classical
  exact if h : ∃ x, f x ≠ 0 ∧ ∀ y, y < x → f y = 0 then f h.choose else 0

theorem first_at (f : X → ℤ) {x : X} (hx : f x ≠ 0) (hb : ∀ y, y < x → f y = 0) :
    first f = f x := by
  have h : ∃ x, f x ≠ 0 ∧ ∀ y, y < x → f y = 0 := ⟨x, hx, hb⟩
  have he : h.choose = x := by
    rcases lt_trichotomy h.choose x with hlt | he | hgt
    · exact (h.choose_spec.1 (hb _ hlt)).elim
    · exact he
    · exact (hx (h.choose_spec.2 _ hgt)).elim
  rw [first, dite_eq_left h, he]

theorem first_all_zero (f : X → ℤ) (h : ∀ x, f x = 0) : first f = 0 := by
  have hn : ¬ ∃ x, f x ≠ 0 ∧ ∀ y, y < x → f y = 0 :=
    fun ⟨x, hx, _⟩ => hx (h x)
  rw [first, dite_eq_right hn]

theorem first_cases (f : X → ℤ) (hf : Set.IsWF {x | f x ≠ 0}) :
    (∀ x, f x = 0) ∨ ∃ x, f x ≠ 0 ∧ ∀ y, y < x → f y = 0 := by
  by_cases h : {x | f x ≠ 0}.Nonempty
  · right
    refine ⟨hf.min h, hf.min_mem h, fun y hy => ?_⟩
    by_contra hn
    exact hf.not_lt_min h hn hy
  · left
    intro x
    by_contra hn
    exact h ⟨x, hn⟩

theorem first_zero (f : X → ℤ) (hf : Set.IsWF {x | f x ≠ 0}) :
    first f = 0 ↔ ∀ x, f x = 0 := by
  refine ⟨fun h => ?_, first_all_zero f⟩
  rcases first_cases f hf with ha | ⟨x, hx, hb⟩
  · exact ha
  · exact (hx ((first_at f hx hb).symm.trans h)).elim

theorem first_neg (f : X → ℤ) (hf : Set.IsWF {x | f x ≠ 0}) :
    first (fun x => -f x) = -first f := by
  rcases first_cases f hf with ha | ⟨x, hx, hb⟩
  · rw [first_all_zero f ha, neg_zero]
    exact first_all_zero _ (fun x => by simp [ha])
  · rw [first_at f hx hb]
    exact first_at _ (x := x) (by simpa using hx) (fun y hy => by simp [hb y hy])

theorem first_comp (f : X → ℤ) (h : Y → X) (hf : Set.IsWF {x | f x ≠ 0})
    (hm : StrictMono h) (hs : Function.Surjective h) :
    first (fun x => f (h x)) = first f := by
  rcases first_cases f hf with ha | ⟨x, hx, hb⟩
  · rw [first_all_zero f ha]
    exact first_all_zero _ (fun y => ha (h y))
  · obtain ⟨z, rfl⟩ := hs x
    rw [first_at f hx hb]
    exact first_at _ (x := z) hx (fun y hy => hb _ (hm hy))

theorem first_single (a : X) (n : ℤ) : first (fun x => if x = a then n else 0) = n := by
  by_cases hn : n = 0
  · subst n
    exact first_all_zero _ (by simp)
  · have he := first_at (fun x => if x = a then n else 0) (x := a)
      (by simpa using hn) (fun y hy => by simp [hy.ne])
    simpa using he

private theorem first_nonneg_at {f : X → ℤ} {x : X} (a : 0 ≤ first f)
    (hb : ∀ y, y < x → f y = 0) : 0 ≤ f x := by
  by_cases hx : f x = 0
  · exact le_of_eq hx.symm
  rwa [first_at f hx hb] at a

/-- At the least point of the union, one input is nonzero and both are nonnegative.
Only values at that point and earlier ones are constrained. -/
theorem first_mul (f g k : X → ℤ) (hf : Set.IsWF {x | f x ≠ 0})
    (hg : Set.IsWF {x | g x ≠ 0}) (hk : Set.IsWF {x | k x ≠ 0})
    (ih : ∀ x, 0 ≤ f x → 0 ≤ g x → 0 ≤ k x ∧ (k x = 0 ↔ f x = 0 ∧ g x = 0))
    (a : 0 ≤ first f) (b : 0 ≤ first g) :
    0 ≤ first k ∧ (first k = 0 ↔ first f = 0 ∧ first g = 0) := by
  have both : ∀ x, f x = 0 → g x = 0 → k x = 0 := by
    intro x hfx hgx
    exact (ih x (le_of_eq hfx.symm) (le_of_eq hgx.symm)).2.mpr ⟨hfx, hgx⟩
  let s := {x | f x ≠ 0} ∪ {x | g x ≠ 0}
  have wf : s.IsWF := hf.union hg
  by_cases hs : s.Nonempty
  · let x := wf.min hs
    have hn : f x ≠ 0 ∨ g x ≠ 0 := wf.min_mem hs
    have prev (y) (hy : y < x) : f y = 0 ∧ g y = 0 := by
      constructor
      · by_contra h
        exact wf.not_lt_min hs (Or.inl h) hy
      · by_contra h
        exact wf.not_lt_min hs (Or.inr h) hy
    obtain ⟨hkx, hiff⟩ := ih x (first_nonneg_at a (fun y hy => (prev y hy).1))
      (first_nonneg_at b (fun y hy => (prev y hy).2))
    have ne : k x ≠ 0 := by
      intro he
      exact hn.elim (fun h => h (hiff.mp he).1) (fun h => h (hiff.mp he).2)
    have eq := first_at k ne (fun y hy => both y (prev y hy).1 (prev y hy).2)
    rw [eq]
    exact ⟨hkx, fun h => (ne h).elim, fun ⟨ha, hb⟩ =>
      hiff.mpr ⟨(first_zero f hf).mp ha x, (first_zero g hg).mp hb x⟩⟩
  · have ha : ∀ x, f x = 0 := fun x => by
      by_contra h
      exact hs ⟨x, Or.inl h⟩
    have hb : ∀ x, g x = 0 := fun x => by
      by_contra h
      exact hs ⟨x, Or.inr h⟩
    have hc := (first_zero k hk).mpr (fun x => both x (ha x) (hb x))
    simp [hc, first_all_zero f ha, first_all_zero g hb]

end K228
