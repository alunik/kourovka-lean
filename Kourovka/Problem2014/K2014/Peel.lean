import K2014.Laws

namespace K2014

/-- A word in an arbitrary family uses only finitely many indices. We record
    the indices, so equal values at different indices cause no ambiguity. -/
private theorem finite_word {F I : Type} [Group F] (a : I → F) (P Q : I → Prop)
    {w : F} (hw : w ∈ Subgroup.closure (a '' {i | P i})) :
    ∃ s : List I, w ∈ Subgroup.closure (a '' {i | P i ∧ (Q i ∨ i ∈ s)}) := by
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨[i], Subgroup.subset_closure ⟨i, ⟨hi, .inr (by simp)⟩, rfl⟩⟩
  | one => exact ⟨[], one_mem _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    refine ⟨s ++ t, mul_mem (Subgroup.closure_mono (Set.image_mono ?_) hs)
      (Subgroup.closure_mono (Set.image_mono ?_) ht)⟩
    · rintro i ⟨hi, h | h⟩
      · exact ⟨hi, .inl h⟩
      · exact ⟨hi, .inr (List.mem_append_left _ h)⟩
    · rintro i ⟨hi, h | h⟩
      · exact ⟨hi, .inl h⟩
      · exact ⟨hi, .inr (List.mem_append_right _ h)⟩
  | inv x _ hx =>
    obtain ⟨s, hs⟩ := hx
    exact ⟨s, inv_mem hs⟩

/-- Move all letters at one distinguished index to the front. -/
private theorem split_index {F I : Type} [Group F] (a : I → F)
    (co : ∀ i j, Commute (a i) (a j)) (i : I) (s : Set I)
    {w : F} (hw : w ∈ Subgroup.closure (a '' insert i s)) :
    ∃ (n : ℤ) (v : F), v ∈ Subgroup.closure (a '' s) ∧ w = a i ^ n * v := by
  have comm : ∀ v ∈ Subgroup.closure (a '' s), Commute (a i) v := by
    intro v hv
    induction hv using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j, _, rfl⟩ := hx
      exact co i j
    | one => exact Commute.one_right _
    | mul _ _ _ _ hx hy => exact hx.mul_right hy
    | inv _ _ hx => exact hx.inv_right
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    rcases hj with rfl | hj
    · exact ⟨1, 1, one_mem _, by simp⟩
    · exact ⟨0, a j, Subgroup.subset_closure ⟨j, hj, rfl⟩, by simp⟩
  | one => exact ⟨0, 1, one_mem _, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨n, u, hu, rfl⟩ := hx
    obtain ⟨m, v, hv, rfl⟩ := hy
    refine ⟨n + m, u * v, mul_mem hu hv, ?_⟩
    rw [zpow_add]
    exact ((comm u hu).symm.zpow_right m).mul_mul_mul_comm _ _
  | inv x _ hx =>
    obtain ⟨n, u, hu, rfl⟩ := hx
    refine ⟨-n, u⁻¹, inv_mem hu, ?_⟩
    rw [mul_inv_rev, zpow_neg]
    exact ((comm u hu).symm.inv_left.zpow_right n).inv_right.eq

/-- If two evaluations agree away from one letter but distinguish it,
    agreement on the word forces the letter's exponent to vanish modulo three. -/
private theorem drop_index {F I H : Type} [Group F] [Group H] (a : I → F)
    (co : ∀ i j, Commute (a i) (a j)) (cu : ∀ i, a i ^ 3 = 1)
    (i : I) (s : Set I) {w : F} (hw : w ∈ Subgroup.closure (a '' insert i s))
    (f g : F →* H) (he : f w = g w) (hne : f (a i) ≠ g (a i))
    (hs : ∀ j ∈ s, f (a j) = g (a j)) :
    w ∈ Subgroup.closure (a '' s) := by
  obtain ⟨n, v, hv, rfl⟩ := split_index a co i s hw
  have hev : f v = g v := by
    refine MonoidHom.eqOn_closure (s := a '' s) ?_ hv
    rintro _ ⟨j, hj, rfl⟩
    exact hs j hj
  rw [map_mul, map_mul, hev] at he
  have hn := mul_right_cancel he
  have cases : n % (↑(3 : ℕ) : ℤ) = 0 ∨ n % (↑(3 : ℕ) : ℤ) = 1 ∨
      n % (↑(3 : ℕ) : ℤ) = (-1 : ℤ) % (↑(3 : ℕ) : ℤ) := by omega
  rw [zpow_eq_zpow_emod' n (cu i)] at hn ⊢
  rcases cases with h | h | h
  · simpa only [h, zpow_zero, one_mul] using hv
  · rw [h, zpow_one] at hn
    exact (hne hn).elim
  · rw [h, ← zpow_eq_zpow_emod' (-1) (cu i), zpow_neg_one, map_inv, map_inv] at hn
    exact (hne (inv_injective hn)).elim

theorem peel {F I : Type} [Group F] (a : I → F)
    (co : ∀ i j, Commute (a i) (a j)) (cu : ∀ i, a i ^ 3 = 1)
    (P Q : I → Prop) (w : F) (hw : w ∈ Subgroup.closure (a '' {i | P i}))
    (test : ∀ i, P i → ¬ Q i → ∃ (H : Type) (_ : Group H) (f g : F →* H),
      f w = g w ∧ f (a i) ≠ g (a i) ∧ ∀ j, P j → j ≠ i → f (a j) = g (a j)) :
    w ∈ Subgroup.closure (a '' {i | Q i}) := by
  obtain ⟨s, hs⟩ := finite_word a P Q hw
  induction s with
  | nil =>
    refine Subgroup.closure_mono (Set.image_mono ?_) hs
    rintro i ⟨_, hi⟩
    simpa using hi
  | cons i s ih =>
    apply ih
    by_cases h : P i ∧ ¬ Q i ∧ i ∉ s
    · obtain ⟨H, gH, f, g, he, hne, hagree⟩ := test i h.1 h.2.1
      refine drop_index a co cu i _ (Subgroup.closure_mono (Set.image_mono ?_) hs)
        f g he hne ?_
      · rintro j ⟨hp, hq | hj⟩
        · exact .inr ⟨hp, .inl hq⟩
        · rcases List.mem_cons.mp hj with hij | ht
          · exact .inl hij
          · exact .inr ⟨hp, .inr ht⟩
      · rintro j ⟨hp, hj⟩
        refine hagree j hp ?_
        rintro rfl
        exact hj.elim h.2.1 h.2.2
    · refine Subgroup.closure_mono (Set.image_mono ?_) hs
      rintro j ⟨hp, hq | hj⟩
      · exact ⟨hp, .inl hq⟩
      · rcases List.mem_cons.mp hj with rfl | ht
        · refine ⟨hp, ?_⟩
          by_contra hn
          exact h ⟨hp, fun hq => hn (.inl hq), fun hx => hn (.inr hx)⟩
        · exact ⟨hp, .inr ht⟩

end K2014
