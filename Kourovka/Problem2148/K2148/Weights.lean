import K2148.Incidence
import Mathlib.Data.Fintype.BigOperators

/-!
# Building the bounded network from triangle weights

Index each node by its actual triangle and coset. Matching the incidence
multisets gives both the integral balance rule and the signed real weight
at that node. Summing the geometric estimate over the triangles gives the
quantitative network bound.
-/

namespace K2148.Correction

open Finset
noncomputable section

variable {C D I : Type} [DecidableEq C]

/-- A row has one node for each coset that occurs in the row. -/
def support (l : List (C × Tag D I)) : Finset C :=
  (l.map Prod.fst).toFinset

theorem tagsAt_absent {x : C} {l : List (C × Tag D I)} (h : x ∉ support l) :
    tagsAt x l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨c, t⟩ := a
    have hc : c ≠ x := by intro hcx; subst c; simp [support] at h
    have hl : x ∉ support l := by simpa [support, Ne.symm hc] using h
    simp [tagsAt, hc, ih hl]

/-- Both ends of an edge are assigned opposite real weights. -/
def Tag.weight (F : D → ℝ) (A : I → ℝ) : Tag D I → ℝ
  | .outEdge e => F e
  | .inEdge e => -F e
  | .terminal i => A i

/-- The signed weight sum at one coset of one row. -/
def weightAt (F : D → ℝ) (A : I → ℝ) (l : List (C × Tag D I)) (x : C) : ℝ :=
  ((tagsAt x l).map (Tag.weight F A)).sum

/-- Forget internal edge names while recording their signed weights. -/
def signed (F : D → ℝ) (A : I → ℝ) (l : List (C × Tag D I)) : List (C × ℝ) :=
  l.map fun p => (p.1, Tag.weight F A p.2)

def score (l : List (C × ℝ)) (x : C) : ℝ :=
  (l.map fun p => if p.1 = x then p.2 else 0).sum

theorem weightAt_eq_score (F : D → ℝ) (A : I → ℝ) (l : List (C × Tag D I)) (x : C) :
    weightAt F A l x = score (signed F A l) x := by
  induction l with
  | nil => simp [weightAt, tagsAt, signed, score]
  | cons p l ih =>
    obtain ⟨y,t⟩ := p
    unfold weightAt signed score at ih ⊢
    by_cases h : y = x <;> simp [tagsAt, h, ih]

theorem score_append (l m : List (C × ℝ)) (x : C) :
    score (l ++ m) x = score l x + score m x := by simp [score]

/-- Transfer the separating-coset inequality on the three sides to
the signed row assembled out of edge ends. -/
theorem weight_bound_of_triangle {F : D → ℝ} {A : I → ℝ}
    {l : List (C × Tag D I)} {ab bc ca : List (C × ℝ)} {B : ℝ}
    (hm : signed F A l = ab ++ bc ++ ca)
    (ht : (∑ x ∈ ((ab ++ bc ++ ca).map Prod.fst).toFinset,
      |score ab x + score bc x + score ca x|) ≤ B) :
    (∑ x ∈ support l, |weightAt F A l x|) ≤ B := by
  have hs : support l = ((ab ++ bc ++ ca).map Prod.fst).toFinset := by
    rw [← hm]
    simp [support, signed, Function.comp_def]
  simp_rw [hs, weightAt_eq_score, hm, score_append]
  exact ht

variable {k : List ℤ} {n B : ℝ} {g : ℕ}

abbrev Row (k : List ℤ) (g : ℕ) := Fin (4 * g + 3 * k.length)

abbrev Site (rows : Row k g → List (C × Tag D (Fin k.length))) :=
  Σ t, ↥(support (rows t))

/-- Incidence multiset before imposing any bound on the network. -/
def incident {V : Type} [DecidableEq V] [Fintype D] [Fintype I]
    (src dst : D → V) (terminal : I → V) (v : V) : Multiset (Tag D I) :=
  ((univ.filter fun e => src e = v).val.map Tag.outEdge) +
  ((univ.filter fun e => dst e = v).val.map Tag.inEdge) +
  ((univ.filter fun i => terminal i = v).val.map Tag.terminal)

theorem incident_weight {V : Type} [DecidableEq V] [Fintype D] [Fintype I]
    (src dst : D → V) (terminal : I → V) (v : V) (F : D → ℝ) (A : I → ℝ) :
    ((incident src dst terminal v).map (Tag.weight F A)).sum =
      diagramDiv src dst F v + ∑ i, diagramMass (terminal i) (A i) v := by
  simp only [incident, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
    Function.comp_def, Tag.weight]
  change (∑ e ∈ univ.filter (fun e => src e = v), F e) +
    (∑ e ∈ univ.filter (fun e => dst e = v), -F e) +
    (∑ i ∈ univ.filter (fun i => terminal i = v), A i) = _
  rw [Finset.sum_neg_distrib, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← sub_eq_add_neg, diagramDiv, Finset.sum_sub_distrib]
  rfl

variable [Fintype D]

/-- One triangle per polygon side including the end triangles of the fan.
The area assumption is local, with the absolute value taken before summing
over the cosets. -/
structure WeightedFan (C D : Type) [DecidableEq C] [Fintype D]
    (k : List ℤ) (n B : ℝ) (g : ℕ) where
  rows : Row k g → List (C × Tag D (Fin k.length))
  src : D → Site rows
  dst : D → Site rows
  terminal : Fin k.length → Site rows
  weight : D → ℝ
  matchTags : ∀ v : Site rows, tagsAt v.2.val (rows v.1) = incident src dst terminal v
  area : ∀ t, (∑ x ∈ support (rows t),
    |weightAt weight (fun i => n * (k.get i : ℝ)) (rows t) x|) ≤ B

namespace WeightedFan

variable (w : WeightedFan C D k n B g)

theorem charge (v : Site w.rows) :
    diagramDiv w.src w.dst w.weight v + diagramTerm k n w.terminal v =
      weightAt w.weight (fun i => n * (k.get i : ℝ)) (w.rows v.1) v.2.val := by
  unfold weightAt
  rw [w.matchTags v, incident_weight]
  rfl

/-- The node bound follows from counting the rows and the local triangle
area estimate. Empty rows and loops need no separate exceptions. -/
theorem estimate :
    (∑ v : Site w.rows, |diagramDiv w.src w.dst w.weight v + diagramTerm k n w.terminal v|) ≤
      B * (4 * (g : ℝ) + 3 * (k.length : ℝ)) := by
  simp_rw [w.charge]
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ _t : Row k g, B := by
      apply Finset.sum_le_sum
      intro t _
      have h := w.area t
      rw [← Finset.sum_attach] at h
      exact h
    _ = _ := by simp [Row, mul_comm]

/-- Network data with the quantitative field now proved. -/
def network : Network k n B g where
  Node := Site w.rows
  Edge := D
  src := w.src
  dst := w.dst
  terminal := w.terminal
  weight := w.weight
  nodeBound := w.estimate

/-- The very same matching of tags supplies the hypotheses used to
transport integral corrections across the fan. -/
theorem localIncidence (t : Row k g) : LocalIncidence w.network (w.rows t) := by
  intro x
  by_cases hx : x ∈ support (w.rows t)
  · let v : Site w.rows := ⟨t, x, hx⟩
    exact Or.inr ⟨v, w.matchTags v⟩
  · exact Or.inl (tagsAt_absent hx)

end WeightedFan

end
end K2148.Correction
