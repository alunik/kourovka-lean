import K814.Series

/-!
A lexicographic pullback of isolated central series. The first homomorphism
orders the elements outside its kernel, and the second refines the kernel.
-/

namespace K814

open scoped Classical

variable {U V W : Type} [Group U] [Group V] [Group W]

def lexRel (p : U → U → Prop) (q : V → V → Prop) (f : W →* U) (g : W →* V)
    (x y : W) : Prop :=
  if f y = 1 then f x = 1 ∧ q (g x) (g y) else p (f x) (f y)

theorem lex_series {p : U → U → Prop} {q : V → V → Prop}
    (sp : ISeries p) (sq : ISeries q) (f : W →* U) (g : W →* V)
    (hj : ∀ x, f x = 1 → g x = 1 → x = 1) : ISeries (lexRel p q f g) := by
  have low {x y : W} (hy : f y = 1) :
      lexRel p q f g x y ↔ f x = 1 ∧ q (g x) (g y) := by
    simp only [lexRel, ite_eq_left hy]
  have high {x y : W} (hy : f y ≠ 1) :
      lexRel p q f g x y ↔ p (f x) (f y) := by
    simp only [lexRel, ite_eq_right hy]
  have project {x y : W} (h : lexRel p q f g x y) : p (f x) (f y) := by
    by_cases hy : f y = 1
    · rw [((low hy).mp h).1]
      exact sp.bot _
    · exact (high hy).mp h
  have kernel {x : W} (hx : x ≠ 1) (h : f x = 1) : g x ≠ 1 :=
    fun e => hx (hj x h e)
  constructor
  · intro x
    by_cases hx : f x = 1
    · exact (low hx).mpr ⟨hx, sq.refl _⟩
    · exact (high hx).mpr (sp.refl _)
  · intro x y z hxy hyz
    by_cases hz : f z = 1
    · obtain ⟨hy, hq⟩ := (low hz).mp hyz
      obtain ⟨hx, hp⟩ := (low hy).mp hxy
      exact (low hz).mpr ⟨hx, sq.trans hp hq⟩
    · exact (high hz).mpr (sp.trans (project hxy) (project hyz))
  · intro x y
    by_cases hx : f x = 1
    · by_cases hy : f y = 1
      · rcases sq.total (g x) (g y) with h | h
        · exact Or.inl ((low hy).mpr ⟨hx, h⟩)
        · exact Or.inr ((low hx).mpr ⟨hy, h⟩)
      · exact Or.inl ((high hy).mpr (hx.symm ▸ sp.bot (f y)))
    · by_cases hy : f y = 1
      · exact Or.inr ((high hx).mpr (hy.symm ▸ sp.bot (f x)))
      · exact (sp.total (f x) (f y)).imp (high hy).mpr (high hx).mpr
  · intro x
    by_cases hx : f x = 1
    · exact (low hx).mpr ⟨map_one f, by rw [map_one]; exact sq.bot _⟩
    · exact (high hx).mpr (by rw [map_one]; exact sp.bot _)
  · intro x h
    obtain ⟨hx, hq⟩ := (low (map_one f)).mp h
    rw [map_one] at hq
    exact hj x hx (sq.sep _ hq)
  · intro x y z hx hy
    by_cases hz : f z = 1
    · obtain ⟨hfx, hqx⟩ := (low hz).mp hx
      obtain ⟨hfy, hqy⟩ := (low hz).mp hy
      exact (low hz).mpr ⟨by simp [hfx, hfy], by rw [map_mul]; exact sq.mul hqx hqy⟩
    · apply (high hz).mpr
      rw [map_mul]
      exact sp.mul (project hx) (project hy)
  · intro x
    by_cases hx : f x = 1
    · exact (low hx).mpr ⟨by simp [hx], by rw [map_inv]; exact sq.inv _⟩
    · exact (high hx).mpr (by rw [map_inv]; exact sp.inv _)
  · intro x n hn
    have hp : p (f x) (f (x ^ n)) := by rw [map_pow]; exact sp.iso _ n hn
    by_cases hpow : f (x ^ n) = 1
    · apply (low hpow).mpr
      rw [hpow] at hp
      exact ⟨sp.sep _ hp, by rw [map_pow]; exact sq.iso _ n hn⟩
    · exact (high hpow).mpr hp
  · intro x y hx h
    by_cases hfx : f x = 1
    · have hc : f (x * y * x⁻¹ * y⁻¹) = 1 := by simp [hfx]
      have hq := ((low hc).mp h).2
      simp only [map_mul, map_inv] at hq
      exact sq.central _ _ (kernel hx hfx) hq
    · have hp := project h
      simp only [map_mul, map_inv] at hp
      exact sp.central _ _ hfx hp
  · intro x y hx hxy hyx
    by_cases hfx : f x = 1
    · obtain ⟨hfy, hy⟩ := (low hfx).mp hyx
      obtain ⟨m,n,hm,hn,h⟩ :=
        sq.rankOne _ _ (kernel hx hfx) ((low hfy).mp hxy).2 hy
      refine ⟨m, n, hm, hn, ?_⟩
      intro h'
      have hc : f (x ^ m * y ^ n) = 1 := by simp [hfx, hfy]
      exact h (by simpa only [map_mul, map_zpow] using ((low hc).mp h').2)
    · obtain ⟨m,n,hm,hn,h⟩ := sp.rankOne _ _ hfx (project hxy) (project hyx)
      refine ⟨m, n, hm, hn, ?_⟩
      intro h'
      exact h (by simpa only [map_mul, map_zpow] using project h')

end K814
