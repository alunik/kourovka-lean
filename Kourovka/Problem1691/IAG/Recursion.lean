import IAG.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
An abstract transfinite construction for simultaneous partial maps. The order
chosen on the index set has small strict initial segments. Only the new points
at each stage count toward the size estimate, which also works at singular rank.
-/

set_option autoImplicit false
noncomputable section
namespace IAG
open Cardinal Set
universe u

namespace RecTools

/-- Choose a step using the entire earlier history, keeping the specification
available by induction even if inconsistent histories cannot be extended. -/
theorem chooseSteps {ι Q : Type u} [LinearOrder ι] [WellFoundedLT ι]
    (defaultQ : Q) (R : (i : ι) → ((j : ι) → j < i → Q) → Q → Prop)
    (step : ∀ i f, (∀ j hj, R j (fun k hk => f k (lt_trans hk hj)) (f j hj)) →
       ∃ q, R i f q) :
    ∃ g : ι → Q, ∀ i, R i (fun j _ => g j) (g i) := by
  classical
  let build (i : ι) (f : (j : ι) → j < i → Q) : Q :=
    if h : ∃ q, R i f q then h.choose else defaultQ
  let g : ι → Q := wellFounded_lt.fix (C := fun _ => Q) build
  refine ⟨g, fun i => ?_⟩
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have h := step i (fun j _ => g j) ih
    have he : g i = build i (fun j _ => g j) := WellFounded.fix_eq ..
    rw [he]
    simp only [build, dite_eq_left h]
    exact h.choose_spec

/-- A small family of finite sets has small union, including the case of a
finite family in countable rank. -/
theorem smallFiniteUnion {ι X : Type u} [Infinite X] (f : ι → Set X)
    (hf : ∀ i, (f i).Finite) (hi : #ι < #X) : Small (⋃ i, f i) := by
  unfold Small
  rcases finite_or_infinite ι with h | h
  · exact (lt_aleph0_iff_set_finite.2 (Set.finite_iUnion hf)).trans_le (aleph0_le_mk X)
  · have hsup : (⨆ i, #(f i)) ≤ ℵ₀ :=
      ciSup_le' fun i => (lt_aleph0_iff_set_finite.2 (hf i)).le
    calc
      #(⋃ i, f i) ≤ #ι * ⨆ i, #(f i) := mk_iUnion_le f
      _ ≤ #ι * ℵ₀ := mul_le_mul' le_rfl hsup
      _ = #ι := mk_mul_aleph0_eq
      _ < #X := hi

/-- Count each letter at the first stage at which it occurs. -/
theorem smallUnion {ι X : Type u} [LinearOrder ι] [WellFoundedLT ι] [Infinite X]
    (S T : ι → Set X) (h : ∀ i x, x ∈ S i → ∃ j, j < i ∧ x ∈ T j)
    (hf : ∀ i, (T i \ S i).Finite) (hi : #ι < #X) : Small (⋃ i, T i) := by
  have inc : ∀ i, T i ⊆ ⋃ j, T j \ S j := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro x hx
      by_cases hs : x ∈ S i
      · obtain ⟨j, hj, hmem⟩ := h i x hs
        exact ih j hj hmem
      · exact mem_iUnion.mpr ⟨i, hx, hs⟩
  exact lt_of_le_of_lt (mk_le_mk_of_subset (iUnion_subset inc))
    (smallFiniteUnion (fun j => T j \ S j) hf hi)

/-- A stage remembers the old frozen set S and the enlarged set T. The
invariant only concerns the base A, which lags T by finitely many points. -/
private structure Stage (W X : Type u) where
  w : W
  A : Set X
  S : Set X
  T : Set X

variable {X W Y : Type u}

private def LimitLaw (V : W → X → Y) (Inv : W → Set X → Prop)
    (Good : W → Set X → Set X → Prop) : Prop :=
  ∀ (B : Set X) (f : X → Y),
    (∀ x ∈ B, ∃ (w : W) (S T : Set X), x ∈ S ∧ S ⊆ T ∧ T ⊆ B ∧
       Set.EqOn (V w) f T ∧ Good w S T) →
    ∃ w : W, Inv w B ∧ Set.EqOn (V w) f B

private structure Valid (V : W → X → Y) (Inv : W → Set X → Prop)
    (Good : W → Set X → Set X → Prop) (Goal : W → X → Set X → Set X → Prop)
    {ι : Type u} (prior : ι → Stage W X) (x : X) (q : Stage W X) : Prop where
  previous : q.S = ⋃ j, (prior j).T
  increase : q.S ⊆ q.T
  covered : x ∈ q.T
  fresh : (q.T \ q.S).Finite
  base : q.A ⊆ q.T
  finite : (q.T \ q.A).Finite
  inv : Inv q.w q.A
  good : Good q.w q.S q.T
  goal : Goal q.w x q.S q.T
  agree : ∀ j, EqOn (V q.w) (V (prior j).w) (prior j).T

variable {V : W → X → Y} {Inv : W → Set X → Prop} {Good : W → Set X → Set X → Prop}

/-- If there is no last stage, each letter in a T appears again in a
subsequent S. The latter is where the local certificate applies. -/
private theorem limitWitness {ι : Type u} [LinearOrder ι] (w₀ : W)
    (lim : LimitLaw V Inv Good) (q : ι → Stage W X)
    (more : ∀ i : ι, ∃ j, i < j)
    (inc : ∀ i j, i < j → (q i).T ⊆ (q j).S)
    (agree : ∀ i j, i < j → EqOn (V (q j).w) (V (q i).w) (q i).T)
    (st : ∀ i, (q i).S ⊆ (q i).T)
    (good : ∀ i, Good (q i).w (q i).S (q i).T) :
    ∃ w, Inv w (⋃ i, (q i).T) ∧ ∀ i, EqOn (V w) (V (q i).w) (q i).T := by
  classical
  let f (x : X) := if h : ∃ i, x ∈ (q i).T then V (q h.choose).w x else V w₀ x
  have hf (i : ι) : EqOn (V (q i).w) f (q i).T := by
    intro x hx
    have h : ∃ i, x ∈ (q i).T := ⟨i, hx⟩
    simp only [f, dite_eq_left h]
    rcases lt_trichotomy i h.choose with hlt | he | hgt
    · exact (agree i _ hlt hx).symm
    · exact congrArg (fun j => V (q j).w x) he
    · exact agree _ i hgt h.choose_spec
  have existsW : ∃ w, Inv w (⋃ i, (q i).T) ∧ EqOn (V w) f (⋃ i, (q i).T) := by
    apply lim _ f
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := more i
    exact ⟨(q j).w, (q j).S, (q j).T, inc i j hj hi, st j,
      subset_iUnion (fun k => (q k).T) j, hf j, good j⟩
  obtain ⟨w, hw, he⟩ := existsW
  exact ⟨w, hw, fun i => (he.mono (subset_iUnion (fun k => (q k).T) i)).trans (hf i).symm⟩

/-- Above a last stage retain its base. In the other case, including empty
history, the limit witness makes the entire old frozen set a valid base. -/
private theorem prepare {ι : Type u} [LinearOrder ι] (w₀ : W)
    (lim : LimitLaw V Inv Good) (q : ι → Stage W X)
    (inc : ∀ i j, i < j → (q i).T ⊆ (q j).S)
    (agree : ∀ i j, i < j → EqOn (V (q j).w) (V (q i).w) (q i).T)
    (st : ∀ i, (q i).S ⊆ (q i).T)
    (good : ∀ i, Good (q i).w (q i).S (q i).T)
    (base : ∀ i, (q i).A ⊆ (q i).T)
    (finite : ∀ i, ((q i).T \ (q i).A).Finite)
    (inv : ∀ i, Inv (q i).w (q i).A) :
    ∃ w A, Inv w A ∧ A ⊆ ⋃ i, (q i).T ∧ ((⋃ i, (q i).T) \ A).Finite ∧
      ∀ i, EqOn (V w) (V (q i).w) (q i).T := by
  classical
  by_cases last : ∃ j : ι, ∀ i, i ≤ j
  · obtain ⟨j, hj⟩ := last
    have hu : (⋃ i, (q i).T) = (q j).T := by
      apply Set.Subset.antisymm _ (subset_iUnion (fun k => (q k).T) j)
      refine iUnion_subset fun i => ?_
      rcases (hj i).eq_or_lt with rfl | h
      · exact Subset.rfl
      · exact (inc i j h).trans (st j)
    rw [hu]
    refine ⟨(q j).w, (q j).A, inv j, base j, finite j, fun i => ?_⟩
    rcases (hj i).eq_or_lt with rfl | h
    · exact eqOn_refl _ _
    · exact agree i j h
  · have more : ∀ i : ι, ∃ j, i < j := by
      intro i
      by_contra hn
      exact last ⟨i, fun j => le_of_not_gt (fun hj => hn ⟨j, hj⟩)⟩
    obtain ⟨w, hw, he⟩ := limitWitness w₀ lim q more inc agree st good
    exact ⟨w, _, hw, Subset.rfl, by simp, he⟩

private def StepLaw (V : W → X → Y) (Inv : W → Set X → Prop)
    (Good : W → Set X → Set X → Prop) (Goal : W → X → Set X → Set X → Prop) : Prop :=
  ∀ (w : W) (A S : Set X) (x : X), Inv w A → A ⊆ S → (S \ A).Finite → Small S →
    ∃ (v : W) (T : Set X), S ⊆ T ∧ x ∈ T ∧ (T \ S).Finite ∧
      EqOn (V v) (V w) S ∧ Inv v A ∧ Good v S T ∧ Goal v x S T

variable {Goal : W → X → Set X → Set X → Prop}

/-- Produce all post-step witnesses in a minimal well-order. -/
private theorem runSteps {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] [Infinite X]
    (label : ι → X) (bound : ∀ i : ι, #(Iio i) < #X) (w₀ : W)
    (step : StepLaw V Inv Good Goal) (lim : LimitLaw V Inv Good) :
    ∃ q : ι → Stage W X, ∀ i : ι,
      Valid V Inv Good Goal (fun j : Iio i => q j.1) (label i) (q i) := by
  refine chooseSteps (ι := ι) (Q := Stage W X) ⟨w₀, ∅, ∅, ∅⟩
    (fun i f r => Valid V Inv Good Goal (fun j : Iio i => f j.1 j.2) (label i) r) ?_
  intro i f ih
  let p : Iio i → Stage W X := fun j => f j.1 j.2
  have hp (j : Iio i) : Valid V Inv Good Goal
      (fun k : Iio j.1 => f k.1 (lt_trans k.2 j.2)) (label j.1) (p j) := ih j.1 j.2
  have inc (j k : Iio i) (h : j < k) : (p j).T ⊆ (p k).S := by
    rw [(hp k).previous]
    intro x hx
    exact mem_iUnion.mpr ⟨⟨j.1, h⟩, hx⟩
  have agree (j k : Iio i) (h : j < k) : EqOn (V (p k).w) (V (p j).w) (p j).T :=
    (hp k).agree ⟨j.1, h⟩
  let B := ⋃ j, (p j).T
  have small : Small B := by
    refine smallUnion (fun j => (p j).S) (fun j => (p j).T) ?_
      (fun j => (hp j).fresh) (bound i)
    intro j x hx
    change x ∈ (p j).S at hx
    rw [(hp j).previous] at hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    exact ⟨⟨k.1, lt_trans k.2 j.2⟩, k.2, hk⟩
  obtain ⟨w, A, hw, hA, hfin, he⟩ := prepare w₀ lim p inc agree
    (fun j => (hp j).increase) (fun j => (hp j).good) (fun j => (hp j).base)
    (fun j => (hp j).finite) (fun j => (hp j).inv)
  obtain ⟨v, T, hBT, hx, hnew, heq, hv, hg, hgoal⟩ :=
    step w A B (label i) hw hA hfin small
  have hTA : (T \ A).Finite := by
    refine (hnew.union hfin).subset ?_
    intro x h
    by_cases hb : x ∈ B
    · exact Or.inr ⟨hb, h.2⟩
    · exact Or.inl ⟨h.1, hb⟩
  refine ⟨⟨v, A, B, T⟩, rfl, hBT, hx, hnew, hA.trans hBT, hTA, hv, hg, hgoal, ?_⟩
  exact fun j => (heq.mono (subset_iUnion (fun k => (p k).T) j)).trans (he j)

/-- A small set cannot meet disjoint additions at every repetition of one
label. Choosing a point of intersection would inject X into the small set. -/
private theorem avoid {ι : Type u} [LinearOrder ι]
    (q : ι → Stage W X) (inc : ∀ i j, i < j → (q i).T ⊆ (q j).S)
    (r : X → ι) (hr : Function.Injective r) (E : Set X) (hE : Small E) :
    ∃ k, Disjoint ((q (r k)).T \ (q (r k)).S) E := by
  classical
  by_contra h
  have pick (k : X) : ∃ y : E, y.1 ∈ (q (r k)).T \ (q (r k)).S := by
    obtain ⟨x, hx, he⟩ := Set.not_disjoint_iff.mp
      (show ¬Disjoint ((q (r k)).T \ (q (r k)).S) E from fun d => h ⟨k, d⟩)
    exact ⟨⟨x, he⟩, hx⟩
  choose y hy using pick
  have inj : Function.Injective y := by
    intro a b hab
    rcases lt_trichotomy (r a) (r b) with hlt | he | hgt
    · exact False.elim ((hy b).2 (inc _ _ hlt (by simpa only [hab] using (hy a).1)))
    · exact hr he
    · exact False.elim ((hy a).2 (inc _ _ hgt (by simpa only [hab] using (hy b).1)))
  exact (not_le.mpr hE) (mk_le_of_injective inj)

end RecTools

open RecTools

/-- Schedule each label as often as the cardinality of the basis, preserving
the previously frozen values and obtaining an outcome disjoint from each
prescribed small forbidden set. -/
theorem schedule {X W : Type u} [Infinite X]
    {Y : Type u} (V : W → X → Y)
    (Inv : W → Set X → Prop)
    (Good : W → Set X → Set X → Prop)
    (Goal : W → X → Set X → Set X → Prop)
    (start : ∃ w, Inv w ∅)
    (step : ∀ (w : W) (A S : Set X) (x : X), Inv w A → A ⊆ S → (S \ A).Finite → Small S →
       ∃ (v : W) (T : Set X), S ⊆ T ∧ x ∈ T ∧ (T \ S).Finite ∧
           Set.EqOn (V v) (V w) S ∧ Inv v A ∧ Good v S T ∧ Goal v x S T)
    (lim : ∀ (B : Set X) (f : X → Y),
       (∀ x ∈ B, ∃ (w : W) (S T : Set X), x ∈ S ∧ S ⊆ T ∧ T ⊆ B ∧
          Set.EqOn (V w) f T ∧ Good w S T) →
       ∃ w : W, Inv w B ∧ Set.EqOn (V w) f B) :
    ∃ w : W, Inv w Set.univ ∧ ∀ x : X, ∀ E : Set X, Small E →
       ∃ (v : W) (S T : Set X), S ⊆ T ∧ Disjoint (T \ S) E ∧
         Set.EqOn (V w) (V v) T ∧ Goal v x S T := by
  classical
  obtain ⟨w₀, _⟩ := start
  have hcard : #(X × X) = #X := by simp [Cardinal.mk_prod]
  obtain ⟨_, _, ho⟩ := Cardinal.exists_ord_eq_type_lt (X × X)
  have hno : NoMaxOrder (X × X) := by
    rw [← Ordinal.isSuccPrelimit_type_lt_iff, ← ho]
    exact (isSuccLimit_ord (aleph0_le_mk (X × X))).isSuccPrelimit
  have bound (i : X × X) : #(Iio i) < #X := (Cardinal.mk_Iio_lt i ho).trans_eq hcard
  obtain ⟨q, hq⟩ := runSteps (V := V) (Inv := Inv) (Good := Good) (Goal := Goal)
    (fun i : X × X => i.1) bound w₀ step lim
  have inc (i j : X × X) (h : i < j) : (q i).T ⊆ (q j).S := by
    rw [(hq j).previous]
    intro x hx
    exact mem_iUnion.mpr ⟨⟨i, h⟩, hx⟩
  have agree (i j : X × X) (h : i < j) : EqOn (V (q j).w) (V (q i).w) (q i).T :=
    (hq j).agree ⟨i, h⟩
  obtain ⟨w, hw, he⟩ := limitWitness (V := V) (Inv := Inv) (Good := Good)
    w₀ lim q (fun i => exists_gt i) inc agree
      (fun i => (hq i).increase) (fun i => (hq i).good)
  have all : (⋃ i, (q i).T) = Set.univ := Set.eq_univ_of_forall fun x =>
    mem_iUnion.mpr ⟨(x, x), (hq (x, x)).covered⟩
  rw [all] at hw
  refine ⟨w, hw, fun x E hE => ?_⟩
  obtain ⟨k, hk⟩ := avoid q inc (fun k : X => (x, k))
    (fun _ _ e => congrArg Prod.snd e) E hE
  exact ⟨(q (x, k)).w, (q (x, k)).S, (q (x, k)).T,
    (hq (x, k)).increase, hk, he (x, k), (hq (x, k)).goal⟩

end IAG
