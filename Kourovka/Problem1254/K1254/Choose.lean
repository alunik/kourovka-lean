import Mathlib.Data.Set.Countable

namespace K1254
abbrev X := Set ℕ
abbrev Y := Set (X × ℕ)
abbrev Z := Set (X × Y × ℕ)
abbrev Idx := X ⊕ (Y ⊕ Z)

theorem avoid {B I : Type} (e : Set B → I) (he : Function.Injective e) (f : B → I) :
    ∃ s, ∀ b, f b ≠ e s := by
  let s : Set B := {b | ∀ t, f b = e t → b ∉ t}
  refine ⟨s, fun b h => ?_⟩
  have n : b ∉ s := fun hb => hb s h hb
  apply n
  intro t ht
  rwa [he (ht.symm.trans h)]

def ix : X → Idx := Sum.inl
def iy (y : Y) : Idx := Sum.inr (Sum.inl y)
def iz (z : Z) : Idx := Sum.inr (Sum.inr z)

theorem choose_three (D : Idx → Idx → Set Idx) (hD : ∀ i j, (D i j).Countable) :
    ∃ (i j k : Idx), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ k ∉ D i j ∧ j ∉ D i k ∧ i ∉ D j k := by
  have : Nonempty Idx := ⟨ix ∅⟩
  choose f hf using fun i j => Set.countable_iff_exists_subset_range.mp (hD i j)
  obtain ⟨z, hz⟩ := avoid iz (by intro a b h; simpa [iz] using h)
    (fun t => f (ix t.1) (iy t.2.1) t.2.2)
  obtain ⟨y, hy⟩ := avoid iy (by intro a b h; simpa [iy] using h)
    (fun t => f (ix t.1) (iz z) t.2)
  obtain ⟨x, hx⟩ := avoid ix (by intro a b h; simpa [ix] using h) (f (iy y) (iz z))
  refine ⟨ix x, iy y, iz z, by simp [ix, iy], by simp [ix, iz], by simp [iy, iz], ?_, ?_, ?_⟩
  · intro h
    obtain ⟨n, hn⟩ := hf _ _ h
    exact hz (x,y,n) hn
  · intro h
    obtain ⟨n, hn⟩ := hf _ _ h
    exact hy (x,n) hn
  · intro h
    obtain ⟨n, hn⟩ := hf _ _ h
    exact hx n hn
end K1254
