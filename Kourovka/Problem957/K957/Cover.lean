import K957.Statement

namespace K957

/-- A quotient detecting a given element, together with its subdirect cover. -/
private structure DetectingCover (s : Set FG) (G : FG) (g : G) where
  H : FG
  E : FG
  p : G →* H
  q : E →* H
  onto_p : Function.Surjective p
  onto_q : Function.Surjective q
  detects : p g ≠ 1
  sep : Separates s E

/-- Images of finite subdirect products form a formation. For subdirect
closure, pull back all the detecting covers at once, using one factor for
each nonidentity element of the finite target. -/
theorem cover_isForm (s : Set FG) : IsForm (cover s) := by
  classical
  constructor
  · intro G H f hf hG
    obtain ⟨E, p, hp, hE⟩ := hG
    exact ⟨E, f.comp p, hf.comp hp, hE⟩
  · intro G hG
    let I := {g : G // g ≠ 1}
    have existsCover (i : I) : Nonempty (DetectingCover s G i.val) := by
      obtain ⟨H, hH, p, hp, hi⟩ := hG i.val i.property
      obtain ⟨E, q, hq, he⟩ := hH
      exact ⟨⟨H, E, p, q, hp, hq, hi, he⟩⟩
    let D (i : I) := Classical.choice (existsCover i)
    let P : Subgroup (G × ((i : I) → (D i).E)) :=
      { carrier := {x | ∀ i, (D i).p x.1 = (D i).q (x.2 i)}
        one_mem' := by
          intro i
          exact (map_one (D i).p).trans (map_one (D i).q).symm
        mul_mem' := by
          intro x y hx hy i
          change (D i).p (x.1 * y.1) = (D i).q (x.2 i * y.2 i)
          rw [map_mul, map_mul, hx i, hy i]
        inv_mem' := by
          intro x hx i
          change (D i).p x.1⁻¹ = (D i).q (x.2 i)⁻¹
          rw [map_inv, map_inv, hx i] }
    let fst : P →* G :=
      { toFun := fun x => x.val.1
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    let coord (i : I) : P →* (D i).E :=
      { toFun := fun x => x.val.2 i
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have lifts (g : G) : ∃ y : (i : I) → (D i).E, (g, y) ∈ P := by
      have h (i : I) := (D i).onto_q ((D i).p g)
      exact ⟨fun i => Classical.choose (h i), fun i => (Classical.choose_spec (h i)).symm⟩
    have onto_fst : Function.Surjective fst := by
      intro g
      obtain ⟨y, hy⟩ := lifts g
      exact ⟨⟨(g, y), hy⟩, rfl⟩
    have onto_coord (i : I) : Function.Surjective (coord i) := by
      intro e
      obtain ⟨g, hg⟩ := (D i).onto_p ((D i).q e)
      obtain ⟨y, hy⟩ := lifts g
      have hmem : (g, Function.update y i e) ∈ P := by
        intro j
        change (D j).p g = (D j).q (Function.update y i e j)
        by_cases h : j = i
        · subst j
          rw [Function.update_self]
          exact hg
        · rw [Function.update_of_ne h]
          exact hy j
      exact ⟨⟨_, hmem⟩, Function.update_self i e y⟩
    refine ⟨⟨P⟩, fst, onto_fst, ?_⟩
    intro x hx
    have detected : ∃ i, coord i x ≠ 1 := by
      by_contra h
      have hc (i : I) : coord i x = 1 := by
        by_contra hi
        exact h ⟨i, hi⟩
      apply hx
      apply Subtype.ext
      apply Prod.ext
      · change x.val.1 = 1
        by_contra h₁
        let i : I := ⟨x.val.1, h₁⟩
        apply (D i).detects
        exact (x.property i).trans ((congrArg (D i).q (hc i)).trans (map_one _))
      · funext i
        exact hc i
    obtain ⟨i, hi⟩ := detected
    obtain ⟨U, hU, f, hf, hne⟩ := (D i).sep (coord i x) hi
    exact ⟨U, hU, f.comp (coord i), hf.comp (onto_coord i), hne⟩

end K957
