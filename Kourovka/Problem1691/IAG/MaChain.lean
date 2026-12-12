import IAG.Small
import IAG.Recursion

/-!
An increasing family of partial bijections can be glued on the union of
their domains. At intermediate stages extend the partial map to a permutation
by cardinality. At the final stage both its domain and range have been covered.
-/
set_option autoImplicit false
noncomputable section
namespace IAG.Match
open Cardinal Set
universe u

structure Piece (X : Type u) where
  D : Set X
  p : Equiv.Perm X

variable {X : Type u} {m n t : Piece X}

def Ext (m n : Piece X) : Prop :=
  m.D ⊆ n.D ∧ EqOn n.p m.p m.D

theorem Ext.refl (m : Piece X) : Ext m m :=
  ⟨Set.Subset.rfl, fun _ _ => rfl⟩

theorem Ext.trans (hm : Ext m n) (hn : Ext n t) : Ext m t :=
  ⟨hm.1.trans hn.1, fun _ hx => (hn.2 (hm.1 hx)).trans (hm.2 hx)⟩

theorem Ext.image (hm : Ext m n) : m.p '' m.D ⊆ n.p '' n.D := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hm.1 hx, hm.2 hx⟩

private theorem glue {I : Type u} (F : I → Piece X)
    (h : ∀ i j, Ext (F i) (F j) ∨ Ext (F j) (F i)) :
    ∃ f : X → X, InjOn f (⋃ i, (F i).D) ∧ ∀ i, EqOn f (F i).p (F i).D := by
  classical
  have chooseAt (x : X) : ∃ y : X, ∀ i, x ∈ (F i).D → y = (F i).p x := by
    by_cases hx : ∃ i, x ∈ (F i).D
    · obtain ⟨i, hi⟩ := hx
      refine ⟨(F i).p x, fun j hj => ?_⟩
      rcases h i j with hij | hji
      · exact (hij.2 hi).symm
      · exact hji.2 hj
    · exact ⟨x, fun i hi => (hx ⟨i, hi⟩).elim⟩
  choose f hf using chooseAt
  refine ⟨f, ?_, fun i x hx => hf x i hx⟩
  intro x hx y hy he
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hy
  rcases h i j with hij | hji
  · exact (F j).p.injective ((hf x j (hij.1 hi)).symm.trans (he.trans (hf y j hj)))
  · exact (F i).p.injective ((hf x i hi).symm.trans (he.trans (hf y i (hji.1 hj))))

variable [Infinite X]

/-- If one can extend a good partial match finitely to include any requested
letter on both sides, one can match every letter simultaneously. -/
theorem total (G : Piece X → Prop)
    (step : ∀ (m : Piece X), G m → Small m.D → ∀ x : X, ∃ n : Piece X,
      G n ∧ Ext m n ∧ x ∈ n.D ∧ x ∈ n.p '' n.D ∧ (n.D \ m.D).Finite)
    (limit : ∀ {I : Type u} (F : I → Piece X) (p : Equiv.Perm X),
      (∀ i, G (F i)) → (∀ i, EqOn p (F i).p (F i).D) → G ⟨⋃ i, (F i).D, p⟩) :
    ∃ p : Equiv.Perm X, G ⟨Set.univ, p⟩ := by
  classical
  obtain ⟨_, _, ho⟩ := exists_ord_eq_type_lt X
  let R (i : X) (f : (j : X) → j < i → Piece X) (q : Piece X) : Prop :=
    G q ∧ (∀ j hj, Ext (f j hj) q) ∧ i ∈ q.D ∧ i ∈ q.p '' q.D ∧
      (q.D \ ⋃ j : Iio i, (f j j.2).D).Finite
  have hs : ∀ i f, (∀ j hj, R j (fun k hk => f k (lt_trans hk hj)) (f j hj)) →
      ∃ q, R i f q := by
    intro i f ih
    let F (j : Iio i) := f j j.2
    have hchain : ∀ j k, Ext (F j) (F k) ∨ Ext (F k) (F j) := by
      intro j k
      rcases lt_trichotomy j k with h|h|h
      · exact Or.inl ((ih k k.2).2.1 j h)
      · subst k
        exact Or.inl (Ext.refl _)
      · exact Or.inr ((ih j j.2).2.1 k h)
    let S (j : Iio i) := ⋃ k : Iio j.val, (f k (lt_trans k.2 j.2)).D
    have hsmall : Small (⋃ j, (F j).D) := by
      refine RecTools.smallUnion S (fun j => (F j).D) ?_
        (fun j => (ih j j.2).2.2.2.2) (mk_Iio_lt i ho)
      intro j x hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      exact ⟨⟨k, lt_trans k.2 j.2⟩, k.2, hk⟩
    obtain ⟨g, hg, hgf⟩ := glue F hchain
    obtain ⟨p, hp⟩ := hsmall.extend hg
    have hp' (j : Iio i) : EqOn p (F j).p (F j).D := fun x hx =>
      (hp (mem_iUnion.mpr ⟨j, hx⟩)).trans (hgf j hx)
    obtain ⟨n, hn, he, hx, hy, hf⟩ :=
      step _ (limit F p (fun j => (ih j j.2).1) hp') hsmall i
    refine ⟨n, hn, ?_, hx, hy, hf⟩
    intro j hj
    exact Ext.trans (m := F ⟨j, hj⟩) ⟨subset_iUnion (fun k => (F k).D) ⟨j, hj⟩, hp' ⟨j, hj⟩⟩ he
  obtain ⟨F, hF⟩ := RecTools.chooseSteps ⟨∅, Equiv.refl X⟩ R hs
  have hchain : ∀ j k, Ext (F j) (F k) ∨ Ext (F k) (F j) := by
    intro j k
    rcases lt_trichotomy j k with h|h|h
    · exact Or.inl ((hF k).2.1 j h)
    · subst k
      exact Or.inl (Ext.refl _)
    · exact Or.inr ((hF j).2.1 k h)
  obtain ⟨g, hg, hgf⟩ := glue F hchain
  have hall : (⋃ j, (F j).D) = Set.univ := eq_univ_of_forall fun x =>
    mem_iUnion.mpr ⟨x, (hF x).2.2.1⟩
  rw [hall] at hg
  have bij : Function.Bijective g := by
    refine ⟨fun _ _ h => hg (mem_univ _) (mem_univ _) h, ?_⟩
    intro y
    obtain ⟨x, hx, he⟩ := (hF y).2.2.2.1
    exact ⟨x, (hgf y hx).trans he⟩
  let p := Equiv.ofBijective g bij
  have out := limit F p (fun i => (hF i).1) hgf
  rw [hall] at out
  exact ⟨p, out⟩
end IAG.Match
