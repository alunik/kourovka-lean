import K62.Defs

/-! The quotient graph and the separation criterion. -/
set_option autoImplicit false
namespace K62
open Subgroup
universe u

variable {G Q A : Type u} [Group G] [Group Q] [CommGroup A]
variable {N : Q → Set Q} {f : Q → Q → A}

def GraphMap (π : G →* Q) (N : Q → Set Q) : Prop :=
  Function.Surjective π ∧ ∀ g h, π h ∈ N (π g) ↔ g*h ≠ h*g

theorem graphMap_of_model (h : Fits N f) (m : Model G f) :
    ∃ π : G →* Q, GraphMap π N := by
  obtain ⟨e, he⟩ := m
  let π : G →* Q := MonoidHom.mk' (fun g => (e g).2) (fun g k => congrArg Prod.snd (he g k))
  refine ⟨π, ?_, ?_⟩
  · intro x
    refine ⟨e.symm (1, x), ?_⟩
    change (e (e.symm (1, x))).2 = x
    rw [e.apply_symm_apply]
  · intro g k
    change (e k).2 ∈ N (e g).2 ↔ g*k ≠ k*g
    rw [h.2.2, ne_eq, ← e.injective.eq_iff, he, he, Prod.mk.injEq, mul_comm (e k).1 (e g).1,
      mul_right_inj, and_comm]

lemma graph_symm (h : Fits N f) {x y : Q} (hxy : y ∈ N x) : x ∈ N y := by
  rw [h.2.2] at hxy ⊢
  exact fun e => hxy ⟨e.1.symm, e.2.symm⟩

def twice (S : Set G) : Subgroup G :=
  centralizer (centralizer S : Set G)

lemma subset_twice (S : Set G) : S ⊆ (twice S : Set G) := by
  intro g hg
  exact mem_centralizer_iff.mpr fun x hx => (mem_centralizer_iff.mp hx g hg).symm

lemma twice_mono {S T : Set G} (h : S ⊆ T) : twice S ≤ twice T :=
  centralizer_le (centralizer_le h)

lemma closed_centralizer (S : Set G) : Closed (centralizer S) :=
  le_antisymm (centralizer_le (subset_twice S)) (subset_twice _)

lemma closed_twice (S : Set G) : Closed (twice S) := closed_centralizer _

lemma closed_inf {B C : Subgroup G} (hb : Closed B) (hc : Closed C) : Closed (B ⊓ C) := by
  change twice _ = _
  refine le_antisymm ?_ (subset_twice _)
  exact le_inf ((twice_mono (show ((B ⊓ C : Subgroup G) : Set G) ⊆ B from inf_le_left)).trans
    (le_of_eq hb)) ((twice_mono (show ((B ⊓ C : Subgroup G) : Set G) ⊆ C from inf_le_right)).trans
    (le_of_eq hc))

lemma cent_union (B C : Subgroup G) :
    centralizer ((B : Set G) ∪ (C : Set G)) =
      centralizer (B : Set G) ⊓ centralizer (C : Set G) := by
  ext g
  simp only [mem_centralizer_iff, mem_inf, Set.mem_union]
  grind

lemma sub_iff : Sublattice G ↔ ∀ B C : Subgroup G, Closed B → Closed C →
    twice ((B : Set G) ∪ (C : Set G)) = B ⊔ C := by
  unfold Sublattice twice
  simp_rw [cent_union]
  exact ⟨fun h B C hb hc => (h B C hb hc).2,
    fun h B C hb hc => ⟨closed_inf hb hc, h B C hb hc⟩⟩

lemma Closed.join {B C : Subgroup G} (hb : Closed B) (hc : Closed C) (h : Sublattice G) :
    Closed (B ⊔ C) := by
  rw [← sub_iff.mp h B C hb hc]
  exact closed_twice _

variable {π : G →* Q}

lemma GraphMap.mem_twice (r : GraphMap π N) (S : Set G) (g : G) :
    g ∈ twice S ↔ N (π g) ⊆ Rows N (π '' S) := by
  constructor
  · intro hg z hz
    obtain ⟨t,rfl⟩ := r.1 z
    by_contra h
    apply (r.2 _ _).mp hz
    apply Eq.symm
    apply mem_centralizer_iff.mp hg
    apply mem_centralizer_iff.mpr
    intro s hs
    exact of_not_not fun hh => h ⟨π s, ⟨s,hs,rfl⟩, (r.2 _ _).mpr hh⟩
  · intro h
    apply mem_centralizer_iff.mpr
    intro t ht
    by_contra htg
    obtain ⟨_, ⟨s,hs,rfl⟩, hst⟩ := h ((r.2 g t).mpr (Ne.symm htg))
    exact (r.2 _ _).mp hst (mem_centralizer_iff.mp ht s hs)

lemma GraphMap.kernel (r : GraphMap π N) {B : Subgroup G} (hb : Closed B) :
    π.ker ≤ B := by
  intro g hg
  have h : π g = 1 := hg
  change twice (B : Set G) = B at hb
  rw [← hb, r.mem_twice, h, ← map_one π]
  intro z hz
  exact ⟨π 1, ⟨1, B.one_mem, rfl⟩, hz⟩

lemma GraphMap.of_outside (r : GraphMap π N) {H : Subgroup Q} {x : Q} (hx : x ∉ H)
    {B : Subgroup G} (hb : Closed B) (hle : B ≤ H.comap π) :
    ∃ z ∈ N x, z ∉ Rows N (π '' (B : Set G)) := by
  rw [← Set.not_subset]
  obtain ⟨g, rfl⟩ := r.1 x
  intro h
  have hg := (r.mem_twice _ _).mpr h
  change twice (B : Set G) = B at hb
  rw [hb] at hg
  exact hx (hle hg)

omit [Group Q] in
lemma row_monotone {S T : Set Q} (N : Q → Set Q) (h : S ⊆ T) : Rows N S ⊆ Rows N T :=
  fun _ ⟨t,ht,hz⟩ => ⟨t,h ht,hz⟩

lemma GraphMap.cover (r : GraphMap π N) (S : Set Q) (g : G) :
    g ∈ twice (π ⁻¹' S) ↔ N (π g) ⊆ Rows N S := by
  rw [r.mem_twice, Set.image_preimage_eq S r.1]

lemma GraphMap.rows_twice (r : GraphMap π N) (S : Set Q) :
    Rows N (π '' (twice (π ⁻¹' S) : Set G)) ⊆ Rows N S := by
  rintro z ⟨_,⟨g,hg,rfl⟩,hz⟩
  exact (r.cover S g).mp hg hz

end K62
