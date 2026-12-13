import Mathlib

set_option autoImplicit false
namespace K1828

/-- Compare functions by inspecting their coordinates in the order given by an
injective key. The functions themselves keep their original domain. -/
private theorem leadingBy {A B C : Type} [Finite A] [Group B] [LinearOrder C]
    (key : A → C) (hinj : Function.Injective key)
    {S T : Subgroup (A → B)} (hlt : T < S) :
    ∃ a : A, ∃ f ∈ S, (∀ c, key c < key a → f c = 1) ∧
      ∀ g ∈ T, (∀ c, key c < key a → g c = 1) → g a ≠ f a := by
  classical
  have firstNontrivial (u : A → B) (hu : u ∉ T) :
      ∃ a, u a ≠ 1 ∧ ∀ c, key c < key a → u c = 1 := by
    have hne : u ≠ 1 := by
      rintro rfl
      exact hu T.one_mem
    have hs : {a | u a ≠ 1}.Nonempty := Function.ne_iff.mp hne
    obtain ⟨a, ha, hmin⟩ := Set.exists_min_image {a | u a ≠ 1} key (Set.toFinite _) hs
    refine ⟨a, ha, fun c hc => ?_⟩
    by_contra h
    exact hc.not_ge (hmin c h)
  -- Choose the longest possible initial segment of identities outside T.
  let D : Set A := {a | ∃ f ∈ S, f ∉ T ∧ ∀ c, key c < key a → f c = 1}
  have hD : D.Nonempty := by
    obtain ⟨f, hf, hnot⟩ := IsConcreteLE.exists_of_lt hlt
    obtain ⟨a, _, hpre⟩ := firstNontrivial f hnot
    exact ⟨a, f, hf, hnot, hpre⟩
  obtain ⟨a, ⟨f, hf, hnot, hpre⟩, hmax⟩ := D.exists_max_image key D.toFinite hD
  refine ⟨a, f, hf, hpre, ?_⟩
  intro g hg hgpre heq
  -- Cancelling an equal leading value would extend that segment.
  have hdiv : f / g ∉ T := by
    intro h
    exact hnot (by simpa only [div_mul_cancel] using T.mul_mem h hg)
  obtain ⟨b, hb, hbpre⟩ := firstNontrivial (f / g) hdiv
  have hba := hmax b ⟨f / g, S.div_mem hf (hlt.le hg), hdiv, hbpre⟩
  apply hb
  change f b / g b = 1
  rcases lt_or_eq_of_le hba with h | h
  · rw [hpre b h, hgpre b h, div_self']
  · rw [hinj h, heq, div_self']

/-- A proper subgroup of a function group misses a leading value. -/
theorem leading {A B : Type} [LinearOrder A] [Finite A] [Group B]
    {S T : Subgroup (A → B)} (hlt : T < S) :
    ∃ a : A, ∃ f ∈ S, (∀ c, c < a → f c = 1) ∧
      ∀ g ∈ T, (∀ c, c < a → g c = 1) → g a ≠ f a :=
  leadingBy (C := A) id Function.injective_id hlt

/-- The same leading-value witness for lexicographically ordered tuples. -/
theorem leadingLex {A : Type} [LinearOrder A] [Finite A] {B : Type} [Group B]
    {n : ℕ} {S T : Subgroup ((Fin n → A) → B)} (hlt : T < S) :
    ∃ a : Fin n → A, ∃ f ∈ S, (∀ c, toLex c < toLex a → f c = 1) ∧
      ∀ g ∈ T, (∀ c, toLex c < toLex a → g c = 1) → g a ≠ f a :=
  leadingBy (C := Lex (Fin n → A)) toLex toLex.injective hlt

end K1828
