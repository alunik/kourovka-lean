import K62.Graph

/-! The filter extension is used only in the binary join direction. -/
set_option autoImplicit false
namespace K62
open Subgroup
universe u
variable {G Q A : Type u} [Group G] [Group Q] [CommGroup A]
variable {N : Q → Set Q} {f : Q → Q → A} {π : G →* Q}

lemma GraphMap.bottom (r : GraphMap π N) (iso : ∀ x, N x = ∅ ↔ x = 1)
    (H : Subgroup Q) : ∃ B : Subgroup G, Closed B ∧ B ≤ H.comap π := by
  refine ⟨twice (π ⁻¹' (∅ : Set Q)), closed_twice _, ?_⟩
  intro g hg
  have h := (r.cover ∅ g).mp hg
  have he : N (π g) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨_, ht, _⟩ := h hz
    exact ht
  rw [mem_comap, (iso _).mp he]
  exact H.one_mem

lemma GraphMap.separate (r : GraphMap π N) (iso : ∀ x, N x = ∅ ↔ x = 1)
    (h : Sublattice G) : Test N := by
  intro H x hx
  obtain ⟨B₀, hc₀, hl₀⟩ := r.bottom iso H
  let D (B : Subgroup G) := N x \ Rows N (π '' (B : Set G))
  have anti : Antitone D := by
    intro B C leBC z hz
    exact ⟨hz.1, fun hz' => hz.2 (row_monotone _ (Set.image_mono leBC) hz')⟩
  let L : Filter Q := {
    sets := {U | ∃ B : Subgroup G, Closed B ∧ B ≤ H.comap π ∧ D B ⊆ U}
    univ_sets := ⟨B₀, hc₀, hl₀, Set.subset_univ _⟩
    sets_of_superset := by
      rintro U V ⟨B,hb,hl,hU⟩ hUV
      exact ⟨B,hb,hl,hU.trans hUV⟩
    inter_sets := by
      rintro U V ⟨B,hb,hl,hU⟩ ⟨C,hc,hl',hV⟩
      exact ⟨B ⊔ C, hb.join hc h, sup_le hl hl', fun _ hz =>
        ⟨hU (anti le_sup_left hz), hV (anti le_sup_right hz)⟩⟩ }
  have : L.NeBot := by
    rw [Filter.neBot_iff]
    intro he
    have hh : ∅ ∈ L := by rw [he]; simp
    obtain ⟨B,hb,hl,hU⟩ := hh
    obtain ⟨z,hz,hn⟩ := r.of_outside hx hb hl
    exact hU (show z ∈ D B from ⟨hz,hn⟩)
  let p := Ultrafilter.of L
  have hp : ∀ B : Subgroup G, Closed B → B ≤ H.comap π → D B ∈ p :=
    fun B hb hl => Ultrafilter.of_le L (show D B ∈ L from ⟨B,hb,hl,Set.Subset.rfl⟩)
  refine ⟨p, Filter.mem_of_superset (hp B₀ hc₀ hl₀) (fun _ hz => hz.1), ?_⟩
  intro S hs
  by_contra hn
  have hl : twice (π ⁻¹' S) ≤ H.comap π := by
    intro g hg
    exact of_not_not fun ng => hn ⟨π g, ng, (r.cover S g).mp hg⟩
  obtain ⟨z,hz,hz'⟩ := Filter.nonempty_of_mem (Filter.inter_mem hs (hp _ (closed_twice _) hl))
  obtain ⟨t,ht,hzt⟩ := hz
  obtain ⟨g,rfl⟩ := r.1 t
  exact hz'.2 ⟨π g, ⟨g, subset_twice (π ⁻¹' S) ht, rfl⟩, hzt⟩

lemma GraphMap.join_of_test (r : GraphMap π N) (h : Test N) : Sublattice G := by
  apply sub_iff.mpr
  intro B C hb hc
  refine le_antisymm ?_ (sup_le (fun g hg => subset_twice _ (Or.inl hg))
    (fun g hg => subset_twice _ (Or.inr hg)))
  intro g hg
  by_contra hg'
  let H := (B ⊔ C).map π
  have out : π g ∉ H := by
    intro hh
    have he : H.comap π = B ⊔ C := comap_map_eq_self ((r.kernel hb).trans le_sup_left)
    exact hg' (he ▸ (show g ∈ H.comap π from hh) : g ∈ B ⊔ C)
  obtain ⟨p, hp, ht⟩ := h H (π g) out
  have bad (K : Subgroup G) (hk : Closed K) (le : K ≤ B ⊔ C) :
      Rows N (π '' (K : Set G)) ∉ p := by
    intro hm
    obtain ⟨y,hy,hn⟩ := ht _ hm
    obtain ⟨v,rfl⟩ := r.1 y
    have hv := (r.mem_twice _ _).mpr hn
    change twice (K : Set G) = K at hk
    rw [hk] at hv
    exact hy (mem_map.mpr ⟨v,le hv,rfl⟩)
  have hu : Rows N (π '' (B : Set G)) ∪ Rows N (π '' (C : Set G)) ∈ p := by
    refine Filter.mem_of_superset hp ?_
    intro z hz
    obtain ⟨_, ⟨v,hv,rfl⟩, hvz⟩ := (r.mem_twice _ _).mp hg hz
    rcases hv with hv | hv
    · exact Or.inl ⟨π v, ⟨v,hv,rfl⟩, hvz⟩
    · exact Or.inr ⟨π v, ⟨v,hv,rfl⟩, hvz⟩
  exact (Ultrafilter.union_mem_iff.mp hu).elim (bad B hb le_sup_left) (bad C hc le_sup_right)

lemma test_finite_iff (hf : Fits N f) [Finite Q] : Test N ↔ Vertex N := by
  constructor
  · intro h H x hx
    obtain ⟨p,hp,hq⟩ := h H x hx
    obtain ⟨z,rfl⟩ := Ultrafilter.eq_pure_of_finite p
    refine ⟨z, hp, ?_⟩
    intro t ht
    have hmem : z ∈ Rows N {t} := ⟨t,rfl,graph_symm hf ht⟩
    obtain ⟨y,hy,hn⟩ := hq {t} hmem
    refine ⟨y,hy,?_⟩
    intro w hw
    obtain ⟨v,hv,hwv⟩ := hn hw
    rw [Set.mem_singleton_iff] at hv
    exact hv ▸ hwv
  · intro h H x hx
    obtain ⟨z,hz,hp⟩ := h H x hx
    refine ⟨pure z,hz,?_⟩
    intro S hs
    obtain ⟨t,ht,hzt⟩ := Ultrafilter.mem_pure.mp hs
    obtain ⟨y,hy,hn⟩ := hp t (graph_symm hf hzt)
    exact ⟨y,hy,fun _ hw => ⟨t,ht,hn hw⟩⟩

end K62
