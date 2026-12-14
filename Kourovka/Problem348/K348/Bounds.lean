import K348.Sums
import Mathlib.SetTheory.Cardinal.Basic

set_option autoImplicit false
universe u
namespace K348
open Function.Embedding

private theorem label_small {G : Type u} [Group G] {v : Vertex.{u}} (hl : Labels v G)
    {I : Type u} (a : v.A ↪ I) (b : v.B ↪ I) : Nonempty (G ↪ I × I) := by
  obtain ⟨N, hn, ⟨f, hf⟩, ⟨g, hg⟩⟩ := hl
  let e : G ≃ (G ⧸ N) × N := Subgroup.groupEquivQuotientProdSubgroup
  exact ⟨e.toEmbedding.trans (((Function.Embedding.ofSurjective g hg).trans b).prodMap
    ((Function.Embedding.ofSurjective f hf).trans a))⟩

/-- There is no common size bound even when the group universe is fixed. -/
private theorem unbounded {R : Cls.{u}} (hr : Radical R) (hn : Nonunit R)
    {C : Set Vertex.{u}} (hc : Cover R C) (I : Type u) :
    ∃ w ∈ C, ¬ (Nonempty (w.A ↪ I) ∧ Nonempty (w.B ↪ I)) := by
  obtain ⟨U, instU, hU, hu⟩ := hn
  let W := Table.mk U
  let J := Set (I × I)
  have hD := sum_mem hr (fun _ : J => W) (fun _ => hu)
  obtain ⟨e⟩ := sum_large J W
  obtain ⟨w, hw, hl⟩ := hc.labels _ hD
  refine ⟨w, hw, ?_⟩
  rintro ⟨⟨a⟩, ⟨b⟩⟩
  obtain ⟨d⟩ := label_small hl a b
  exact Function.cantor_injective (e.trans d) (e.trans d).injective

theorem bounds_of_cover {R : Cls.{u}} (hr : Radical R) (hn : Nonunit R)
    {C : Set Vertex.{u}} (hc : Cover R C) : Bounded C := by
  intro ι s hs D
  let F := fun i : ι => (s i).A ⊕ (s i).B
  let I := D ⊕ (Σ i, F i)
  obtain ⟨w, hw, hbig⟩ := unbounded hr hn hc I
  refine ⟨w, hw, ?_, ?_⟩
  · have d : D ↪ I := inl
    rcases Function.Embedding.total I w.A with ha | ha
    · exact Or.inl ⟨d.trans ha.some⟩
    rcases Function.Embedding.total I w.B with hb | hb
    · exact Or.inr ⟨d.trans hb.some⟩
    exact (hbig ⟨ha, hb⟩).elim
  · intro i
    rcases hc.chain (s i) (hs i) w hw with h | ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
    · exact h
    have e : F i ↪ I := (sigmaMk (β := F) i).trans inr
    apply False.elim
    exact hbig ⟨⟨(Function.Embedding.ofSurjective f hf).trans (inl.trans e)⟩,
      ⟨(Function.Embedding.ofSurjective g hg).trans (inr.trans e)⟩⟩

end K348
