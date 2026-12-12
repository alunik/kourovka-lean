import K2148.Marking
import Mathlib.Data.Fintype.Sum

/-!
# Tagging the boundary of the lifted polygon

Index the marks of each forward side by their positions. Its translated
inverse uses the same indices in reverse order. Disjoint sums keep separate
occurrences distinct, even for repeated letters or repeated vertices.
Terminal indices are the original positions in the list of exponents.
-/

noncomputable section
namespace K2148

open Correction Polygon Marking

namespace BoundaryConstruction

variable {X Y D I E Q G C : Type}

/-- The two ends of every named internal edge. The naming map can include
these edges into a larger type with further edges for the diagonals. -/
private def ends (I : Type) [Fintype X] (e : X → D) : Multiset (Tag D I) :=
  Finset.univ.val.map (Tag.outEdge ∘ e) + Finset.univ.val.map (Tag.inEdge ∘ e)

private theorem ends_sum (I : Type) [Fintype X] [Fintype Y] (e : X ⊕ Y → D) :
    ends I e = ends I (e ∘ Sum.inl) + ends I (e ∘ Sum.inr) := by
  have split : (Finset.univ : Finset (X ⊕ Y)).val =
      Finset.univ.val.map Sum.inl + Finset.univ.val.map Sum.inr := rfl
  simp only [ends, split, Multiset.map_add, Multiset.map_map, Function.comp_def]
  ac_rfl

private def sideTags (s : RawSide Q G C D I) : Multiset (Tag D I) :=
  ↑(s.marks.map Prod.snd)

private theorem boundary_cons (s : RawSide Q G C D I) (w : List (RawSide Q G C D I)) :
    boundaryTags (s :: w) = sideTags s + boundaryTags w := by
  simp only [boundaryTags, sideTags, List.flatMap_cons, Multiset.coe_add]

variable [Group Q] [Group G] [MulAction G C] [DecidableEq C] {B : ℝ}

private def AtSide (M : Marking G C B) (p : Q →* G) (F : D → ℝ) (A : I → ℝ)
    (a : G) (s : RawSide Q G C D I) : Prop :=
  s.start = a ∧ signed F A s.marks = M.marks a (a * p s.label)

private theorem AtSide.prepend {M : Marking G C B} {p : Q →* G}
    {F : D → ℝ} {A : I → ℝ} {a : G}
    {s : RawSide Q G C D I} {w : List (RawSide Q G C D I)}
    (hs : AtSide M p F A a s) (hw : Walk M p F A (a * p s.label) w) :
    Walk M p F A a (s :: w) := .cons hs.1 hs.2 hw

/-- Mark a side at `a` and its inverse at an arbitrary second vertex `b`. -/
private theorem paired (M : Marking G C B) (p : Q →* G) (A : I → ℝ)
    (a b : G) (x : Q) :
    ∃ (X : Type) (_ : Fintype X) (f : X → ℝ),
      ∀ (D : Type) (e : X → D) (F : D → ℝ), (∀ i, F (e i) = f i) →
      ∃ s : Pairing G C D,
        AtSide M p F A a (s.forward I x) ∧
        AtSide M p F A b (s.backward I p x) ∧
        sideTags (s.forward I x) + sideTags (s.backward I p x) = ends I e := by
  let l := M.marks a (a * p x)
  let t := b * (a * p x)⁻¹
  have ht : t * (a * p x) = b := by simp only [t, mul_assoc, inv_mul_cancel, mul_one]
  have ht' : t * a = b * p (x⁻¹) := by simp [t, mul_assoc]
  refine ⟨Fin l.length, inferInstance, fun i => (l.get i).2, ?_⟩
  intro D e F he
  let s : Pairing G C D := ⟨a, t, List.ofFn fun i => ((l.get i).1, e i)⟩
  have forward : signed F A (s.forward I x).marks = l := by
    simp only [s, Pairing.forward, signed, List.map_ofFn]
    change List.ofFn (fun i : Fin l.length => ((l.get i).1, F (e i))) = l
    simp only [he]
    exact List.ofFn_get l
  refine ⟨s, ⟨rfl, forward⟩, ⟨ht, ?_⟩, ?_⟩
  · calc
      signed F A (s.backward I p x).marks =
          (signed F A (s.forward I x).marks).reverse.map (fun v => (t • v.1, -v.2)) := by
            simp [s, Pairing.forward, Pairing.backward, signed, Tag.weight,
              List.map_reverse, Function.comp_def]
      _ = M.marks (t * (a * p x)) (t * a) := by
        rw [forward, M.translate, M.reverse a (a * p x), List.map_map]
        rfl
      _ = M.marks b (b * p (s.backward I p x).label) := by rw [ht, ht']; rfl
  · simp only [sideTags, s, Pairing.forward, Pairing.backward,
      List.map_reverse, Multiset.coe_reverse, List.map_ofFn, ends, Fin.univ_val_map]
    rfl

variable [Group E] {n : ℝ}

/-- The order of the input terminal list is preserved. We allow arbitrary
indices here so the induction works with every remaining suffix. -/
private theorem holesOnly (π : E →* Q) (p : Q →* G) (base : C) (u : E)
    (M : Marking G C B)
    (hu : ∀ a : G, ∀ j : ℤ, j ≠ 0 →
      M.marks a (a * p (π u ^ j)) = [(a • base, n * (j : ℝ))])
    (v : I → E) (k : I → ℤ) (hk : ∀ i, k i ≠ 0) (R : List I) (a : G) :
    ∃ (X : Type) (_ : Fintype X) (f : X → ℝ),
      ∀ (D : Type) (e : X → D) (F : D → ℝ), (∀ i, F (e i) = f i) →
      ∃ P : List (Hole E G C D I),
        P.map (Hole.pairData k) = R.map (fun i => (v i, k i)) ∧
        P.map Hole.index = R ∧
        Walk M p F (fun i => n * (k i : ℝ)) a (P.flatMap (Hole.sides π p base u k)) ∧
        boundaryTags (P.flatMap (Hole.sides π p base u k)) =
          ends I e + ↑(R.map (Tag.terminal (D := D))) := by
  induction R generalizing a with
  | nil =>
    refine ⟨Fin 0, inferInstance, fun _ => 0, ?_⟩
    intro D e F _
    exact ⟨[], rfl, rfl, .nil _, by simp [boundaryTags, ends]⟩
  | cons i R ih =>
    let A : I → ℝ := fun j => n * (k j : ℝ)
    let x := π (v i)
    let a₁ := a * p x
    let a₂ := a₁ * p (π u ^ k i)
    let a₃ := a₂ * p (x⁻¹)
    obtain ⟨X, iX, f, hX⟩ := paired M p A a a₂ x
    obtain ⟨Y, iY, g, hY⟩ := ih a₃
    refine ⟨X ⊕ Y, inferInstance, Sum.elim f g, ?_⟩
    intro D e F he
    obtain ⟨s, hs, hs', htags⟩ := hX D (e ∘ Sum.inl) F (fun j => he (.inl j))
    obtain ⟨P, hpair, hindex, hwalk, htail⟩ := hY D (e ∘ Sum.inr) F (fun j => he (.inr j))
    let h : Hole E G C D I := ⟨v i, s, a₁, i⟩
    let mid : RawSide Q G C D I := ⟨a₁, [(a₁ • base, .terminal i)], π u ^ k i⟩
    have hm : AtSide M p F A a₁ mid := ⟨rfl, (hu a₁ (k i) (hk i)).symm⟩
    refine ⟨h :: P, ?_, ?_, ?_, ?_⟩
    · rw [List.map_cons, hpair]
      rfl
    · rw [List.map_cons, hindex]
    · exact hs.prepend (hm.prepend (hs'.prepend hwalk))
    · change boundaryTags (s.forward I x :: mid :: s.backward I p x ::
        P.flatMap (Hole.sides π p base u k)) = _
      have hmid : sideTags mid = {Tag.terminal i} := rfl
      rw [boundary_cons, boundary_cons, boundary_cons, hmid, htail, ends_sum, ← htags,
        List.map_cons, ← Multiset.cons_coe, ← Multiset.singleton_add]
      ac_rfl

/-- Prepend successive commutators. Opposite sides are separated by a side
of the other pair, so each backward starting point is calculated explicitly. -/
private theorem assemble (π : E →* Q) (p : Q →* G) (base : C) (u : E)
    (M : Marking G C B)
    (hu : ∀ a : G, ∀ j : ℤ, j ≠ 0 →
      M.marks a (a * p (π u ^ j)) = [(a • base, n * (j : ℝ))])
    (v : I → E) (k : I → ℤ) (hk : ∀ i, k i ≠ 0) (R : List I)
    (L : List (E × E)) (a : G) :
    ∃ (X : Type) (_ : Fintype X) (f : X → ℝ),
      ∀ (D : Type) (e : X → D) (F : D → ℝ), (∀ i, F (e i) = f i) →
      ∃ (H : List (Handle E G C D)) (P : List (Hole E G C D I)),
        H.map Handle.letters = L ∧
        P.map (Hole.pairData k) = R.map (fun i => (v i, k i)) ∧
        P.map Hole.index = R ∧
        (let w := H.flatMap (Handle.sides I π p) ++ P.flatMap (Hole.sides π p base u k)
         Walk M p F (fun i => n * (k i : ℝ)) a w ∧
           boundaryTags w = ends I e + ↑(R.map (Tag.terminal (D := D)))) := by
  induction L generalizing a with
  | nil =>
    obtain ⟨X, iX, f, hX⟩ := holesOnly π p base u M hu v k hk R a
    refine ⟨X, iX, f, ?_⟩
    intro D e F he
    obtain ⟨P, hP⟩ := hX D e F he
    exact ⟨[], P, rfl, hP⟩
  | cons l L ih =>
    let A : I → ℝ := fun i => n * (k i : ℝ)
    let x := π l.1
    let y := π l.2
    let a₁ := a * p x
    let a₂ := a₁ * p y
    let a₃ := a₂ * p (x⁻¹)
    let a₄ := a₃ * p (y⁻¹)
    obtain ⟨X, iX, f, hX⟩ := paired M p A a a₂ x
    obtain ⟨Y, iY, g, hY⟩ := paired M p A a₁ a₃ y
    obtain ⟨Z, iZ, h, hZ⟩ := ih a₄
    refine ⟨(X ⊕ Y) ⊕ Z, inferInstance, Sum.elim (Sum.elim f g) h, ?_⟩
    intro D e F he
    let e' := e ∘ Sum.inl
    obtain ⟨s, hs, hs', hst⟩ :=
      hX D (e' ∘ Sum.inl) F (fun i => he (.inl (.inl i)))
    obtain ⟨t, ht, ht', htt⟩ :=
      hY D (e' ∘ Sum.inr) F (fun i => he (.inl (.inr i)))
    obtain ⟨H, P, hL, hp, hi, hw, htail⟩ :=
      hZ D (e ∘ Sum.inr) F (fun j => he (.inr j))
    let m : Handle E G C D := ⟨l, s, t⟩
    refine ⟨m :: H, P, ?_, hp, hi, ?_, ?_⟩
    · rw [List.map_cons, hL]
    · exact hs.prepend (ht.prepend (hs'.prepend (ht'.prepend hw)))
    · change boundaryTags (s.forward I x :: t.forward I y :: s.backward I p x ::
        t.backward I p y :: (H.flatMap (Handle.sides I π p) ++
        P.flatMap (Hole.sides π p base u k))) = _
      rw [boundary_cons, boundary_cons, boundary_cons, boundary_cons, htail, ends_sum,
        ends_sum I (e ∘ Sum.inl)]
      dsimp only [e'] at hst htt
      rw [← hst, ← htt]
      ac_rfl

end BoundaryConstruction

variable {E Q G C : Type} [Group E] [Group Q] [Group G] [MulAction G C]
  [DecidableEq C] {n B : ℝ}

/-- A finite tagged boundary for the given commutators and conjugates. The
edge names may subsequently be embedded into a type also indexing the radial
marks of the fan. The coverage identity counts every occurrence with its sign. -/
theorem marked_boundary (π : E →* Q) (p : Q →* G) (base : C) (u : E)
    (L : List (E × E)) (T : List (E × ℤ)) (M : Marking G C B)
    (hu : ∀ a : G, ∀ j : ℤ, j ≠ 0 →
      M.marks a (a * p (π u ^ j)) = [(a • base, n * (j : ℝ))])
    (hT : ∀ t ∈ T, t.2 ≠ 0) :
    let k := T.map Prod.snd
    ∃ (D₀ : Type) (_ : Fintype D₀) (F₀ : D₀ → ℝ),
      ∀ (D : Type) (e : D₀ → D) (F : D → ℝ), (∀ i, F (e i) = F₀ i) →
      ∃ (H : List (Handle E G C D)) (P : List (Hole E G C D (Fin k.length))),
        H.map Handle.letters = L ∧
        P.map (Hole.pairData k.get) = T ∧
        P.map Hole.index = List.ofFn id ∧
        (let w := H.flatMap (Handle.sides (Fin k.length) π p) ++
                    P.flatMap (Hole.sides π p base u k.get)
         Walk M p F (fun i => n * (k.get i : ℝ)) 1 w ∧
           boundaryTags w = Finset.univ.val.map (Tag.outEdge ∘ e) +
             Finset.univ.val.map (Tag.inEdge ∘ e) +
             (Finset.univ : Finset (Fin k.length)).val.map Tag.terminal) := by
  intro k
  let R := List.ofFn (id : Fin k.length → Fin k.length)
  have hlen : k.length = T.length := List.length_map Prod.snd
  let v : Fin k.length → E := fun i => (T.get (Fin.cast hlen i)).1
  have hs (i : Fin k.length) : k.get i = (T.get (Fin.cast hlen i)).2 := by
    simp [k]
  have hk (i : Fin k.length) : k.get i ≠ 0 := by
    rw [hs]
    exact hT _ (List.get_mem _ _)
  have hR : R.map (fun i => (v i, k.get i)) = T := by
    rw [show R = List.ofFn id from rfl, List.map_ofFn]
    simp only [Function.comp_def, id_eq, hs, v, Prod.mk.eta]
    rw [List.ofFn_congr hlen]
    simp
  obtain ⟨D₀, iD₀, F₀, h⟩ := BoundaryConstruction.assemble π p base u M hu v k.get hk R L 1
  refine ⟨D₀, iD₀, F₀, ?_⟩
  intro D e F he
  obtain ⟨H, P, hL, hp, hi, hw, ht⟩ := h D e F he
  refine ⟨H, P, hL, hp.trans hR, hi, hw, ?_⟩
  rw [ht, Fin.univ_val_map]
  simp only [R, List.map_ofFn, Function.comp_id]
  rfl

end K2148
