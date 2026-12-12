import Embedding.Construction
import Embedding.Length

/-! Olshanskii's two-generator question, Kourovka Notebook 18.73(a). -/
set_option autoImplicit false
universe u

namespace Embedding1873

/-- Every finitely generated group of derived length l ≥ 2 embeds into the
commutator subgroup of a two-generator group of derived length exactly l+1. -/
theorem kourovka_18_73a {G : Type u} [Group G] [Group.FG G]
    (l : ℕ) (hl : 2 ≤ l) (hd : Subgroup.derivedSeries G l = ⊥)
    (hne : Subgroup.derivedSeries G (l - 1) ≠ ⊥) :
    ∃ (H : Type u) (_ : Group H),
      (∃ x y : H, Subgroup.closure ({x, y} : Set H) = ⊤) ∧
      (∃ e : G →* H, Function.Injective e ∧ e.range ≤ commutator H) ∧
      Subgroup.derivedSeries H (l + 1) = ⊥ ∧ Subgroup.derivedSeries H l ≠ ⊥ := by
  obtain ⟨H, hgen, e, he, her⟩ := two_generator_copy G
  obtain ⟨f, hf⟩ := project_derived H
  exact ⟨H, inferInstance, hgen, ⟨e, he, her⟩, derivedLength_transfer e he her f hf l hl hd hne⟩

end Embedding1873
