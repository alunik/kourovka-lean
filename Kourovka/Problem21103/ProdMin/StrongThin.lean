import ProdMin.StrongBits

/-!
# Thinning finite sets of tags

Pressing down bounds the tags below the current index on an unbounded
subfamily. We can further fix a finite number of bits separating all tags
within each set, the prefix of the index, and a natural number parameter.
-/

noncomputable section
namespace ProdMin.Strong

open Cardinal Order Set

variable {K : Type}

private lemma separated_length (b : K ↪ (ℕ → Bool)) (s : Finset K) :
    ∃ n, Separated b s n := by
  obtain ⟨n, hn⟩ := finiteNat (fun p : s × s => delta b p.1 p.2)
  refine ⟨n, ?_⟩
  intro a ha a' ha' he
  by_contra h
  exact (hn (⟨a, ha⟩, ⟨a', ha'⟩)).not_ge ((le_delta b h).mpr he)

variable [LinearOrder K] [WellFoundedLT K] [IsRegularCardinalOrder K]
  [Nonempty K] [NoMaxOrder K]

/-- A common bound for the lower tags and a common separating prefix
length on an unbounded set of indices. -/
theorem thin [Infinite K] (h : #K = succ #ℕ) (b : K ↪ (ℕ → Bool))
    (T : K → Finset K) (k : K → ℕ) :
    ∃ (S : Set K) (τ : K) (q : Key), (∀ x, ∃ i ∈ S, x < i) ∧
      ∀ i ∈ S, τ < i ∧ (∀ t ∈ T i, t < τ ∨ i ≤ t) ∧
        Separated b (T i) q.1 ∧ bits b q.1 i = q.2.1 ∧ k i = q.2.2 := by
  have hk : #ℕ < #K := by rw [h]; exact lt_succ _
  let P (i τ : K) := ∀ t ∈ T i, t < τ ∨ i ≤ t
  have hp (i : K) (_ : i ∈ (univ : Set K)) (hi : High ℕ i) : ∃ τ < i, P i τ := by
    let V := {a : T i // a.val < i}
    obtain ⟨τ, hτ, hb⟩ :=
      hi.fn finite_lt (fun a : V => a.val.val) (fun a => a.property)
    refine ⟨τ, hτ, ?_⟩
    intro t ht
    rcases lt_or_ge t i with hti | hti
    · exact Or.inl (hb ⟨⟨t, ht⟩, hti⟩)
    · exact Or.inr hti
  obtain ⟨τ, hτ⟩ := press (rich_all hk) P hp
  let S := {i | τ < i ∧ P i τ}
  have hs (x : K) : ∃ i ∈ S, x < i := by
    obtain ⟨i, _, _, hi, hp'⟩ := hτ (max τ x)
    exact ⟨i, ⟨(le_max_left _ _).trans_lt hi, hp'⟩, (le_max_right _ _).trans_lt hi⟩
  choose L hL using fun i => separated_length b (T i)
  let f (i : K) : Key := ⟨L i, bits b (L i) i, k i⟩
  have hkey : #Key < #K := small (by simpa using hk)
  obtain ⟨q, hq⟩ := pigeon hkey S hs f
  refine ⟨{i | i ∈ S ∧ f i = q}, τ, q, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi, hx, he⟩ := hq x
    exact ⟨i, ⟨hi, he⟩, hx⟩
  · intro i hi
    rw [← hi.2]
    exact ⟨hi.1.1, hi.1.2, hL i, rfl, rfl⟩

end ProdMin.Strong
