import K21116.Basic

/-! Branch structure of the group of eventually diagonal automorphisms. -/
namespace K21116
noncomputable section
open scoped Classical
variable {X : ℕ → Type}

namespace LevelProof

abbrev Vertex (X : ℕ → Type) (n : ℕ) := ∀ i : Fin n, X i.val

def front (n : ℕ) (x : Path X) : Vertex X n := fun i => x i.val

theorem front_iff {n : ℕ} {x y : Path X} :
    front n x = front n y ↔ Same n x y := by
  constructor
  · exact fun h i hi => congrFun h ⟨i, hi⟩
  · exact fun h => funext fun i => h i.val i.isLt

theorem front_of_same {n k : ℕ} {x y : Path X} (hn : n ≤ k) (h : Same k x y) :
    front n x = front n y :=
  front_iff.mpr fun i hi => h i (hi.trans_le hn)

theorem front_preserves {p : Perm X} (hp : Preserves p) (n : ℕ) (x y : Path X) :
    front n (p x) = front n (p y) ↔ front n x = front n y := by
  rw [front_iff, front_iff, hp]

/-- Restriction of a level fixer to one cylinder. -/
def slice {n : ℕ} (p : Perm X) (fix : ∀ x, front n (p x) = front n x)
    (a : Vertex X n) : Perm X where
  toFun x := if front n x = a then p x else x
  invFun x := if front n x = a then p.symm x else x
  left_inv x := by
    by_cases h : front n x = a <;> simp [h, fix x]
  right_inv x := by
    have hx : front n (p.symm x) = front n x := by
      simpa using (fix (p.symm x)).symm
    by_cases h : front n x = a <;> simp [h, hx]

theorem slice_apply {n : ℕ} (p : Perm X) (fix : ∀ x, front n (p x) = front n x)
    (a : Vertex X n) (x : Path X) :
    slice p fix a x = if front n x = a then p x else x := rfl

theorem slice_preserves {n : ℕ} {p : Perm X} (hp : Preserves p)
    (fix : ∀ x, front n (p x) = front n x) (a : Vertex X n) :
    Preserves (slice p fix a) := by
  have fixed (x : Path X) : front n (slice p fix a x) = front n x := by
    rw [slice_apply]
    split
    · exact fix x
    · rfl
  intro k x y
  rcases le_total k n with hk | hk
  · have hx := front_of_same hk (front_iff.mp (fixed x))
    have hy := front_of_same hk (front_iff.mp (fixed y))
    rw [← front_iff, ← front_iff, hx, hy]
  · by_cases hxy : front n x = front n y
    · rw [slice_apply, slice_apply, hxy]
      split
      · exact hp k x y
      · exact Iff.rfl
    · constructor
      · intro h
        exact (hxy ((fixed x).symm.trans ((front_of_same hk h).trans (fixed y)))).elim
      · exact fun h => (hxy (front_of_same hk h)).elim

theorem slice_model (ρ : Action X) {n : ℕ} {p : Perm X} (hp : Model ρ p)
    (fix : ∀ x, front n (p x) = front n x) (a : Vertex X n) :
    Model ρ (slice p fix a) := by
  obtain ⟨m, hm⟩ := hp
  refine ⟨max m n, fun x => ?_⟩
  obtain ⟨b, hb⟩ := hm x
  by_cases hx : front n x = a
  · refine ⟨b, fun y h i hi => ?_⟩
    have hy := (front_of_same (le_max_right m n) h).symm.trans hx
    rw [slice_apply, ite_eq_left hy]
    exact hb y (front_iff.mp (front_of_same (le_max_left m n) h)) i
      ((le_max_left m n).trans hi)
  · refine ⟨1, fun y h i _ => ?_⟩
    have hy : front n y ≠ a := fun e => hx ((front_of_same (le_max_right m n) h).trans e)
    rw [slice_apply, ite_eq_right hy, map_one]
    rfl

theorem level_transitive (ρ : Action X) (G : Subgroup (Perm X))
    (hG : ∀ p, p ∈ G ↔ Preserves p ∧ Model ρ p) (n : ℕ) (x y : Path X) :
    ∃ g : G, Same n (g.val x) y := by
  let σ : ∀ i, Equiv.Perm (X i) :=
    fun i => if i < n then Equiv.swap (x i) (y i) else Equiv.refl _
  let p : Perm X := Equiv.piCongrRight σ
  have hp : p ∈ G := by
    apply (hG p).mpr
    constructor
    · intro k z w
      exact ⟨fun h i hi => (σ i).injective (h i hi),
        fun h i hi => congrArg (σ i) (h i hi)⟩
    · refine ⟨n, fun _ => ⟨1, fun z _ i hi => ?_⟩⟩
      change σ i (z i) = ρ i 1 (z i)
      simp [σ, not_lt.mpr hi]
  refine ⟨⟨p, hp⟩, fun i hi => ?_⟩
  change σ i (x i) = y i
  simp [σ, hi]

variable [∀ i, Nontrivial (X i)]

def extend {n : ℕ} (a : Vertex X n) : Path X :=
  fun i => if hi : i < n then a ⟨i, hi⟩ else Classical.arbitrary (X i)

theorem front_extend {n : ℕ} (a : Vertex X n) : front n (extend a) = a := by
  funext i
  simp [front, extend, i.isLt]

theorem isolated (ρ : Action X) (G : Subgroup (Perm X))
    (hG : ∀ p, p ∈ G ↔ Preserves p ∧ Model ρ p)
    {n : ℕ} (g : G) (fix : ∀ x, front n (g.val x) = front n x)
    (a : Vertex X n) :
    ∃ f ∈ rigidLevel G n, ∀ x, f.val x = if front n x = a then g.val x else x := by
  have hg := (hG g.val).mp g.property
  have hm : slice g.val fix a ∈ G := (hG _).mpr
    ⟨slice_preserves hg.1 fix a, slice_model ρ hg.2 fix a⟩
  refine ⟨⟨slice g.val fix a, hm⟩, ?_, fun _ => rfl⟩
  apply Subgroup.subset_closure
  refine ⟨extend a, fun y h => ?_⟩
  have hy : front n y ≠ a := fun e => h (front_iff.mp ((front_extend a).trans e.symm))
  exact ite_eq_right hy

variable [∀ i, Fintype (X i)]

/-- At a fixed finite level the product of all the restrictions is the original
permutation. The induction adds one cylinder to the support at a time. -/
theorem fixer_mem (ρ : Action X) (G : Subgroup (Perm X))
    (hG : ∀ p, p ∈ G ↔ Preserves p ∧ Model ρ p)
    {n : ℕ} (g : G) (fix : ∀ x, front n (g.val x) = front n x) :
    g ∈ rigidLevel G n := by
  have partial_product (s : Finset (Vertex X n)) :
      ∃ f ∈ rigidLevel G n, ∀ x, f.val x = if front n x ∈ s then g.val x else x := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨1, (rigidLevel G n).one_mem, fun x => by simp⟩
    | @insert a s ha ih =>
      obtain ⟨f, hf, ef⟩ := ih
      obtain ⟨u, hu, eu⟩ := isolated ρ G hG g fix a
      refine ⟨u * f, (rigidLevel G n).mul_mem hu hf, fun x => ?_⟩
      change u.val (f.val x) = _
      rw [ef]
      by_cases hx : front n x ∈ s
      · have hxa : front n x ≠ a := by
          intro h
          exact ha (h ▸ hx)
        rw [ite_eq_left hx, eu, fix x, ite_eq_right hxa, ite_eq_left (Finset.mem_insert_of_mem hx)]
      · rw [ite_eq_right hx, eu]
        simp [hx]
  obtain ⟨f, hf, ef⟩ := partial_product Finset.univ
  have he : f = g := by
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro x
    simpa using ef x
  exact he ▸ hf

/-- Cosets can be distinguished by the induced functions on the finite level. -/
theorem finite_index (ρ : Action X) (G : Subgroup (Perm X))
    (hG : ∀ p, p ∈ G ↔ Preserves p ∧ Model ρ p) (n : ℕ) :
    (rigidLevel G n).FiniteIndex := by
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  have hs : ∀ q : G ⧸ rigidLevel G n, ∃ p : G, (p : G ⧸ rigidLevel G n) = q :=
    QuotientGroup.mk_surjective
  choose rep hrep using hs
  refine Finite.of_injective
    (fun q : G ⧸ rigidLevel G n => fun a : Vertex X n => front n ((rep q).val (extend a))) ?_
  intro u v huv
  refine (hrep u).symm.trans (Eq.trans ?_ (hrep v))
  apply QuotientGroup.eq.mpr
  apply fixer_mem ρ G hG
  intro x
  have hu := front_preserves ((hG _).mp (rep u).property).1 n
  have hv := front_preserves ((hG _).mp (rep v).property).1 n
  have he : front n ((rep u).val x) = front n ((rep v).val x) :=
    ((hu _ _).mpr (front_extend (front n x))).symm.trans
      ((congrFun huv (front n x)).trans ((hv _ _).mpr (front_extend (front n x))))
  change front n ((rep u).val.symm ((rep v).val x)) = front n x
  apply (hu _ _).mp
  rw [Equiv.apply_symm_apply, he]

end LevelProof

theorem branch [∀ i, Fintype (X i)] [∀ i, Nontrivial (X i)]
    (ρ : Action X) (G : Subgroup (Perm X))
    (hG : ∀ p, p ∈ G ↔ Preserves p ∧ Model ρ p) : Branch G where
  preserves g := ((hG _).mp g.property).1
  transitive := LevelProof.level_transitive ρ G hG
  rigid := LevelProof.finite_index ρ G hG

end
end K21116
