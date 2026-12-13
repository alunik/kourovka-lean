import Mathlib

set_option autoImplicit false

namespace K1828

/-! Tuples ordered by embeddings preserving first occurrences.

We use the ordering and substitution of Aichinger, Mayr and McKenzie,
*On the number of finite algebraic structures*, §3. Marking each position
with the set of earlier letters lets us apply Higman's lemma directly. -/

private theorem coloredHigman {X Y : Type} [Finite X] [Finite Y]
    (w : ℕ → List X) (color : ℕ → Y) :
    ∃ i j, i < j ∧ color i = color j ∧ List.Sublist (w i) (w j) := by
  obtain ⟨g, hg⟩ := (Finite.wellQuasiOrdered (@Eq Y)).exists_monotone_subseq color
  have hx : (Set.univ : Set X).PartiallyWellOrderedOn Eq :=
    Set.finite_univ.partiallyWellOrderedOn
  have hw := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ Eq hx
  obtain ⟨i, j, hij, hs⟩ := hw.exists_lt (f := fun k => w (g k))
    (fun _ _ _ => Set.mem_univ _)
  refine ⟨g i, g j, g.strictMono hij, hg i j hij.le, ?_⟩
  obtain ⟨l, he, hl⟩ := List.sublistForall₂_iff.mp hs
  rw [List.forall₂_eq_eq_eq] at he
  exact he.symm ▸ hl

private theorem tupleEmbedding {X : Type} {n m : ℕ} {u : Fin n → X} {v : Fin m → X}
    (hs : List.Sublist (List.ofFn u) (List.ofFn v)) :
    ∃ h : Fin n → Fin m, StrictMono h ∧ ∀ k, u k = v (h k) := by
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hs
  have hu : (List.ofFn u).length = n := List.length_ofFn
  have hv : (List.ofFn v).length = m := List.length_ofFn
  refine ⟨fun k => Fin.cast hv (f (Fin.cast hu.symm k)), ?_, ?_⟩
  · exact (Fin.cast_strictMono hv).comp (f.strictMono.comp (Fin.cast_strictMono hu.symm))
  · intro k
    have he := hf (Fin.cast hu.symm k)
    rw [List.get_ofFn, List.get_ofFn] at he
    exact he

private def marked {A : Type} {n : ℕ} (a : Fin n → A) (k : Fin n) : A × Set A :=
  (a k, {x | ∃ l, l < k ∧ a l = x})

private theorem repeatTuple {A : Type} [LinearOrder A] {n m : ℕ}
    (a : Fin n → A) (b : Fin m → A) (hr : Set.range a = Set.range b)
    (h : Fin n → Fin m) (hh : StrictMono h) (he : ∀ k, marked a k = marked b (h k)) :
    ∃ σ : Fin m → Fin n, Function.Surjective σ ∧ a ∘ σ = b ∧
      ∀ c : Fin n → A, toLex c < toLex a → toLex (c ∘ σ) < toLex b := by
  have hv : ∀ k, a k = b (h k) := fun k => congrArg Prod.fst (he k)
  -- Invert h on its image. Elsewhere use the first occurrence in a.
  have pick : ∀ q, ∃ k, a k = b q ∧ h k ≤ q ∧ ∀ l, h l = q → k = l := by
    intro q
    by_cases hq : ∃ k, h k = q
    · obtain ⟨k, rfl⟩ := hq
      exact ⟨k, hv k, le_rfl, fun _ hl => hh.injective hl.symm⟩
    · have hn : {k | a k = b q}.Nonempty := by
        change b q ∈ Set.range a
        rw [hr]
        exact ⟨q, rfl⟩
      obtain ⟨k, hk, hmin⟩ := wellFounded_lt.has_min {k | a k = b q} hn
      refine ⟨k, hk, le_of_not_gt ?_, fun l hl => (hq ⟨l, hl⟩).elim⟩
      intro hqk
      have hp : b q ∈ (marked b (h k)).2 := ⟨q, hqk, rfl⟩
      rw [← he k] at hp
      obtain ⟨l, hl, hlq⟩ := hp
      exact hmin l hlq hl
  choose σ hσ hle hinv using pick
  refine ⟨σ, fun k => ⟨h k, hinv (h k) k rfl⟩, funext hσ, ?_⟩
  intro c hc
  change ∃ k, (∀ l, l < k → c l = a l) ∧ c k < a k at hc
  obtain ⟨k, hk, hck⟩ := hc
  change ∃ p, (∀ q, q < p → c (σ q) = b q) ∧ c (σ p) < b p
  refine ⟨h k, ?_, ?_⟩
  · intro q hq
    exact (hk (σ q) (hh.lt_iff_lt.mp ((hle q).trans_lt hq))).trans (hσ q)
  · rw [hinv (h k) k rfl, ← hv k]
    exact hck

/-- Two equally colored tuples admit a surjective variable substitution
preserving every strict lexicographic comparison with the earlier tuple. -/
theorem goodPair {A B : Type} [LinearOrder A] [Finite A] [Finite B]
    (n : ℕ → ℕ) (a : ∀ i, Fin (n i) → A) (t : ℕ → B) :
    ∃ i j, i < j ∧ t i = t j ∧ ∃ σ : Fin (n j) → Fin (n i),
      Function.Surjective σ ∧ a i ∘ σ = a j ∧
      ∀ c : Fin (n i) → A, toLex c < toLex (a i) → toLex (c ∘ σ) < toLex (a j) := by
  obtain ⟨i, j, hij, hcolor, hs⟩ := coloredHigman
    (fun i => List.ofFn (marked (a i))) (fun i => (t i, Set.range (a i)))
  obtain ⟨h, hh, he⟩ := tupleEmbedding hs
  exact ⟨i, j, hij, congrArg Prod.fst hcolor,
    repeatTuple (a i) (a j) (congrArg Prod.snd hcolor) h hh he⟩

end K1828
