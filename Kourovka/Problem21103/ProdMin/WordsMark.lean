import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup

namespace ProdMin

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- The ordered pairs of corresponding letters receive tags starting at one.
A pair containing an absent letter, or with unlike first positions, has tag zero. -/
def mark (u v : List α) (i j : α) : ℕ :=
  if i ∈ u ∧ j ∈ v ∧ u.idxOf i = v.idxOf j then u.idxOf i + 1 else 0

private theorem idx_map (f : α → β) (hf : Function.Injective f) (u : List α) (i : α) :
    (u.map f).idxOf (f i) = u.idxOf i := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x = i
    · subst x
      simp
    · simp [hf.eq_iff, h, ih]

theorem mark_map (f g : α → β) (hf : Function.Injective f) (hg : Function.Injective g)
    (u v : List α) (i j : α) : mark (u.map f) (v.map g) (f i) (g j) = mark u v i j := by
  simp [mark, idx_map f hf, idx_map g hg, List.mem_map, hf.eq_iff, hg.eq_iff]

theorem mark_get (u v : List α) (hu : u.Nodup) (hv : v.Nodup)
    (i : ℕ) (hi : i < u.length) (hj : i < v.length) :
    mark u v u[i] v[i] = i+1 := by
  simp [mark, List.getElem_mem, hu.idxOf_getElem, hv.idxOf_getElem]

theorem get_of_mark (u v : List α) (i j : α) (p : ℕ)
    (h : mark u v i j = p+1) : u[p]? = some i ∧ v[p]? = some j := by
  unfold mark at h
  split at h
  next hm =>
    rcases hm with ⟨hi,hj,he⟩
    have hp := Nat.succ.inj h
    rw [← hp, List.getElem?_idxOf hi, he, List.getElem?_idxOf hj]
    exact ⟨rfl,rfl⟩
  next => omega

end ProdMin
