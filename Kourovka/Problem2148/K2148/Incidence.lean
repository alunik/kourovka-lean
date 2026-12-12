import K2148.RawSide
import K2148.Transport

/-!
# From a static incidence diagram to every balanced correction

Each geometric mark is tagged by an end of an internal edge or by a
terminal. At each coset in a triangle the multiset of tags is either
empty or the multiset incident to one node of the network. The check
involves no choice of flow or corrected labels.
-/

namespace K2148.Correction

open Finset

variable {Q G C D I : Type} [DecidableEq C]

/-- All the tags attached to a given coset, with multiplicity. -/
def tagsAt (x : C) : List (C × Tag D I) → Multiset (Tag D I)
  | [] => 0
  | (c, t) :: l => (if c = x then {t} else 0) + tagsAt x l

/-- A forward radial edge is the outgoing end in this triangle. -/
def outgoing (r : List (C × D)) : List (C × Tag D I) :=
  r.map fun v => (v.1, .outEdge v.2)

/-- The last edge of a triangle traverses the next radial side backwards. -/
def incoming (r : List (C × D)) : List (C × Tag D I) :=
  r.reverse.map fun v => (v.1, .inEdge v.2)

def evalMarks (F : D → ℤ) (A : I → ℤ) (m : List (C × Tag D I)) : List (C × ℤ) :=
  m.map fun v => (v.1, Tag.value F A v.2)

def evalRadial (F : D → ℤ) (r : List (C × D)) : List (C × ℤ) :=
  r.map fun v => (v.1, F v.2)

theorem total_evalMarks (F : D → ℤ) (A : I → ℤ) (m : List (C × Tag D I)) (x : C) :
    total (evalMarks F A m) x = ((tagsAt x m).map (Tag.value F A)).sum := by
  induction m with
  | nil => simp [evalMarks, total, tagsAt]
  | cons p m ih =>
    obtain ⟨c,t⟩ := p
    change total ((c, Tag.value F A t) :: evalMarks F A m) x = _
    by_cases h : c = x <;> simp [total_cons, tagsAt, h, ih]

variable {k : List ℤ} {n B : ℝ} {g : ℕ}

/-- The signs include both ends of a loop, and different parallel edges
have distinct edge indices. -/
def nodeTags (net : Network k n B g) (v : net.Node) :
    Multiset (Tag net.Edge (Fin k.length)) :=
  ((univ.filter fun e => net.src e = v).val.map Tag.outEdge) +
  ((univ.filter fun e => net.dst e = v).val.map Tag.inEdge) +
  ((univ.filter fun i => net.terminal i = v).val.map Tag.terminal)

theorem nodeTags_sum (net : Network k n B g) (v : net.Node)
    (F : net.Edge → ℤ) (A : Fin k.length → ℤ) :
    ((nodeTags net v).map (Tag.value F A)).sum =
      diagramDiv net.src net.dst F v + ∑ i, diagramMass (net.terminal i) (A i) v := by
  simp only [nodeTags, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
    Function.comp_def, Tag.value]
  change (∑ e ∈ univ.filter (fun e => net.src e = v), F e) +
    (∑ e ∈ univ.filter (fun e => net.dst e = v), -F e) +
    (∑ i ∈ univ.filter (fun i => net.terminal i = v), A i) = _
  rw [Finset.sum_neg_distrib, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← sub_eq_add_neg, diagramDiv, Finset.sum_sub_distrib]
  rfl

/-- A condition on indices only. -/
def LocalIncidence (net : Network k n B g)
    (m : List (C × Tag net.Edge (Fin k.length))) : Prop :=
  ∀ x, tagsAt x m = 0 ∨ ∃ v : net.Node, tagsAt x m = nodeTags net v

variable {net : Network k n B g}

theorem LocalIncidence.balanced {m : List (C × Tag net.Edge (Fin k.length))}
    (h : LocalIncidence net m) {F : net.Edge → ℤ} {A : Fin k.length → ℤ}
    (hb : net.Balanced F A) (x : C) :
    total (evalMarks F A m) x = 0 := by
  rw [total_evalMarks]
  rcases h x with hx | ⟨v, hv⟩
  · simp [hx]
  · rw [hv, nodeTags_sum, hb v]

variable [Group Q] [Group G]

/-- Read one triangle at a time. The first radial list shared with the
previous triangle is read forwards and the next one backwards. -/
inductive Strip (net : Network k n B g) (p : Q →* G) (d : G → G → ℕ) (δ : G → C → ℕ) :
    Q → List (C × net.Edge) → List (RawSide Q G C net.Edge (Fin k.length)) → Prop where
  | nil (z) : Strip net p d δ z [] []
  | cons {z : Q} {r t : List (C × net.Edge)}
      {x : RawSide Q G C net.Edge (Fin k.length)}
      {w : List (RawSide Q G C net.Edge (Fin k.length))}
      (he : x.start = p z)
      (hab : OrderedSide d δ 1 x.start (r.map Prod.fst))
      (hbc : OrderedSide d δ x.start (p (z * x.label)) (x.marks.map Prod.fst))
      (hca : OrderedSide d δ (p (z * x.label)) 1 (t.reverse.map Prod.fst))
      (hi : LocalIncidence net (outgoing r ++ x.marks ++ incoming t))
      (ht : Strip net p d δ (z * x.label) t w) :
      Strip net p d δ z r (x :: w)

def Incidence (net : Network k n B g) (p : Q →* G) (d : G → G → ℕ) (δ : G → C → ℕ)
    (w : List (RawSide Q G C net.Edge (Fin k.length))) : Prop :=
  Strip net p d δ 1 [] w

variable {p : Q →* G} {d : G → G → ℕ} {δ : G → C → ℕ}
  {w : List (RawSide Q G C net.Edge (Fin k.length))}
  {F : net.Edge → ℤ} {A : Fin k.length → ℤ}

theorem Strip.fan {z : Q} {r : List (C × net.Edge)}
    (h : Strip net p d δ z r w) (hb : net.Balanced F A) :
    Fan p d δ z (evalRadial F r) (w.map (RawSide.eval F A)) := by
  induction h with
  | nil z => exact .nil z
  | @cons z r t x w he hab hbc hca hi _ ih =>
    rw [List.map_cons]
    refine Fan.cons (t := evalRadial F t) he ?_ ?_ ?_ ?_ ih
    · simpa [RawSide.eval, evalRadial, Function.comp_def] using hab
    · simpa [RawSide.eval, Function.comp_def] using hbc
    · simpa [RawSide.eval, backwards, evalRadial, Function.comp_def] using hca
    · intro v
      simpa [RawSide.eval, evalMarks, outgoing, incoming, Tag.value, evalRadial,
        backwards, Function.comp_def] using hi.balanced hb v

/-- Every balanced integer flow on a statically marked polygon gives
a fan of triangles with zero total correction at each coset. -/
theorem Incidence.fan (h : Incidence net p d δ w) (hb : net.Balanced F A) :
    Fan p d δ 1 [] (w.map (RawSide.eval F A)) :=
  Strip.fan h hb

end K2148.Correction
