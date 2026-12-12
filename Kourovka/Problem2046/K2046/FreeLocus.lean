import Mathlib

/-! # Detecting a permutation on a product boundary
The moved-coordinate argument is adapted from D. Ursu, Theorem 5.6 and Remark 5.7,
arXiv:1910.13495. The orbits of the permutation group here need only separate elements.
-/
noncomputable section
open Set Function Topology
namespace K2046

variable {I Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- Vary one coordinate of a product in a prescribed open neighbourhood. -/
lemma vary_coordinate {s : Set ((I → Y) × Z)} (hs : IsOpen s) {p} (hp : p ∈ s)
    (i : I) (D : Set Y) (hd : Dense D) :
    ∃ q ∈ s, q.1 i ∈ D ∧ ∀ j, j ≠ i → q.1 j = p.1 j := by
  classical
  let u : Y → ((I → Y) × Z) := fun y => (update p.1 i y, p.2)
  have hu : Continuous u :=
    ((continuous_const (y := p.1)).update (A := fun _ : I => Y) i (continuous_id (X := Y))).prodMk (continuous_const (y := p.2))
  have hu₀ : p.1 i ∈ u ⁻¹' s := by simpa [u] using hp
  obtain ⟨y, hy, hyD⟩ := dense_iff_inter_open.mp hd _ (hs.preimage hu) ⟨_, hu₀⟩
  exact ⟨u y, hy, by simpa [u] using hyD, fun j h => update_of_ne h _ _⟩

lemma move_two_coordinates (hY : ∀ y : Y, Dense ({y}ᶜ : Set Y))
    {i j : I} (hij : i ≠ j) (f : Y → Y) :
    Dense {p : (I → Y) × Z | p.1 i ≠ f (p.1 j)} := by
  apply dense_iff_inter_open.mpr
  rintro s hs ⟨p, hp⟩
  obtain ⟨q, hq, hne, h⟩ := vary_coordinate hs hp i _ (hY (f (p.1 j)))
  exact ⟨q, hq, show q.1 i ≠ f (q.1 j) by rw [h j hij.symm]; exact hne⟩

lemma move_one_coordinate {i : I} {f : Y → Y} (hf : Dense {y : Y | f y ≠ y}) :
    Dense {p : (I → Y) × Z | f (p.1 i) ≠ p.1 i} := by
  apply dense_iff_inter_open.mpr
  rintro s hs ⟨p, hp⟩
  obtain ⟨q, hq, hne, _⟩ := vary_coordinate hs hp i _ hf
  exact ⟨q, hq, hne⟩

/-- From the two possible ways of detecting a nonidentity element, build a dense free locus. -/
theorem dense_free_locus {G : Type*} [Group G] [MulAction G ((I → Y) × Z)]
    [ContinuousConstSMul G ((I → Y) × Z)] [T2Space Y] [T2Space Z]
    [BaireSpace ((I → Y) × Z)] (Γ : Subgroup G) [Countable Γ]
    (hY : ∀ y : Y, Dense ({y}ᶜ : Set Y))
    (hm : ∀ g ∈ Γ, g ≠ (1 : G) →
      (∃ (i j : I) (f : Y → Y), i ≠ j ∧
        ∀ p : (I → Y) × Z, (g • p).1 i = f (p.1 j)) ∨
      (∃ (i : I) (f : Y → Y), Dense {y | f y ≠ y} ∧
        ∀ p : (I → Y) × Z, (g • p).1 i = f (p.1 i))) :
    Dense {x : (I → Y) × Z | ∀ g ∈ Γ, g • x = x → g = (1 : G)} := by
  let S := {g : Γ // (g : G) ≠ 1}
  let U : S → Set ((I → Y) × Z) := fun g => {p | (g.val.val • p) ≠ p}
  have ho : ∀ g, IsOpen (U g) := fun g =>
    (isClosed_eq (continuous_const_smul g.val.val) continuous_id).isOpen_compl
  have hd : ∀ g, Dense (U g) := by
    rintro ⟨⟨g, hg⟩, hn⟩
    rcases hm g hg hn with ⟨i,j,f,hij,h⟩ | ⟨i,f,hf,h⟩
    · refine (move_two_coordinates (Z := Z) hY hij f).mono ?_
      intro p hne he
      change g • p = p at he
      exact hne ((congrArg (fun q : (I → Y) × Z => q.1 i) he).symm.trans (h p))
    · refine (move_one_coordinate (Z := Z) (i := i) hf).mono ?_
      intro p hne he
      change g • p = p at he
      exact hne ((h p).symm.trans (congrArg (fun q : (I → Y) × Z => q.1 i) he))
  refine (dense_iInter_of_isOpen ho hd).mono ?_
  intro x hx g hg he
  by_contra hn
  exact (mem_iInter.mp hx (⟨⟨g,hg⟩,hn⟩ : S)) he

end K2046
