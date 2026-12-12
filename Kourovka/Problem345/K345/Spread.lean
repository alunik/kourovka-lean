import K345.Double

namespace K345
-- Normalize the two embeddings of finite ordinals before linear arithmetic.
local macro "bound_index" : tactic =>
  `(tactic| ((try simp only [Fin.le_def, Fin.lt_def, Fin.ext_iff,
    Fin.val_castAdd, Fin.val_natAdd] at *) <;> omega))

variable {n m : ℕ} {x : MU n}

/-- Odd entries in both end blocks, and throughout long enough intervals. -/
structure Packed (x : MU n) (m : ℕ) : Prop where
  first : ∃ i j : Fin n, i<j ∧ j.val < m ∧ ¬(2:ℤ) ∣ x.val i j
  last : ∃ i j : Fin n, i<j ∧ n ≤ i.val + m ∧ ¬(2:ℤ) ∣ x.val i j
  spread : Spread x (m+m)

theorem packed_start (hx : Upper x) (ho : ¬ EvenM x) : Packed x n := by
  unfold EvenM at ho
  push Not at ho
  obtain ⟨i,j,h⟩ := ho
  have hij : i < j := by
    by_contra! h'
    exact h (by rw [hx i j h']; exact dvd_zero _)
  have hd : ¬(2:ℤ) ∣ x.val i j := by simpa [Matrix.one_apply,hij.ne] using h
  exact ⟨⟨i,j,hij,j.isLt,hd⟩, ⟨i,j,hij,by bound_index,hd⟩, fun a b h => by bound_index⟩

theorem Packed.double (h : Packed x m) : Packed (twice n x) m := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨i,j,hij,hj,ho⟩ := h.first
    exact ⟨i.castAdd n, j.castAdd n, by bound_index, by bound_index, by rw [twice_ll]; exact ho⟩
  · obtain ⟨i,j,hij,hi,ho⟩ := h.last
    exact ⟨Fin.natAdd n i, Fin.natAdd n j, by bound_index, by bound_index, by rw [twice_rr]; exact ho⟩
  · intro a b hab
    by_cases hb : b.val < n
    · obtain ⟨i,j,ha',hij,hb',ho⟩ :=
        h.spread ⟨a.val,by bound_index⟩ ⟨b.val,hb⟩ hab
      exact ⟨i.castAdd n, j.castAdd n, by bound_index, by bound_index, by bound_index, by rw [twice_ll]; exact ho⟩
    by_cases ha : n ≤ a.val
    · obtain ⟨i,j,ha',hij,hb',ho⟩ :=
        h.spread ⟨a.val-n,by bound_index⟩ ⟨b.val-n,by bound_index⟩ (by simp only; bound_index)
      exact ⟨Fin.natAdd n i, Fin.natAdd n j, by bound_index, by bound_index, by bound_index, by rw [twice_rr]; exact ho⟩
    by_cases hc : a.val + m ≤ n
    · obtain ⟨i,j,hij,hi,ho⟩ := h.last
      exact ⟨i.castAdd n, j.castAdd n, by bound_index, by bound_index, by bound_index, by rw [twice_ll]; exact ho⟩
    · obtain ⟨i,j,hij,hj,ho⟩ := h.first
      exact ⟨Fin.natAdd n i, Fin.natAdd n j, by bound_index, by bound_index, by bound_index, by rw [twice_rr]; exact ho⟩

theorem leading_not_even (h : LeadingOdd x) : ¬ EvenM x := by
  obtain ⟨i,j,hij,ho,_⟩ := h
  intro he
  exact ho (by simpa [Matrix.one_apply,hij.ne] using he i j)
end K345
