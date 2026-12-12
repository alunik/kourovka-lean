import K2148.Marking
import K2148.Tagging
import Mathlib.Data.Fintype.Sum

/-! The triangles swept out by a fixed boundary, with a separate
finite edge name for every mark on every radial side. -/

noncomputable section
namespace K2148.Marking
open Correction List

variable {G C Q D I : Type} {B : ℝ}

def tags (l : List (C × Tag D I)) : Multiset (Tag D I) := ↑(l.map Prod.snd)

def rowTags (l : List (List (C × Tag D I))) : Multiset (Tag D I) := (l.map tags).sum

def ends (I : Type) {R : Type} [Fintype R] (e : R → D) : Multiset (Tag D I) :=
  Finset.univ.val.map (Tag.outEdge ∘ e) + Finset.univ.val.map (Tag.inEdge ∘ e)

theorem univ_map_sum {R S T : Type} [Fintype R] [Fintype S] (f : R ⊕ S → T) :
    Finset.univ.val.map f = Finset.univ.val.map (f ∘ Sum.inl) + Finset.univ.val.map (f ∘ Sum.inr) := by
  rw [← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.disjSum,
    Multiset.map_add, Multiset.map_map, Multiset.map_map]

theorem ends_sum {R S : Type} [Fintype R] [Fintype S] (e : R ⊕ S → D) :
    ends I e = ends I (e ∘ Sum.inl) + ends I (e ∘ Sum.inr) := by
  unfold ends
  rw [univ_map_sum, univ_map_sum (Tag.inEdge ∘ e)]
  simp only [Function.comp_assoc]
  ac_rfl

def radial (l : List (C × ℝ)) (e : Fin l.length → D) : List (C × D) :=
  ofFn (fun i => ((l.get i).1, e i))

theorem radial_ends (l : List (C × ℝ)) (e : Fin l.length → D) :
    tags (outgoing (radial l e)) + tags (incoming (radial l e)) = ends I e := by
  simp only [tags, outgoing, incoming, radial, ends, map_reverse,
    Multiset.coe_reverse, map_ofFn, Fin.univ_val_map, Function.comp_def]

theorem radial_signed (l : List (C × ℝ)) (e : Fin l.length → D)
    (F : D → ℝ) (A : I → ℝ) (h : ∀ i, F (e i) = (l.get i).2) :
    signed F A (outgoing (radial l e)) = l := by
  simp only [signed, outgoing, radial, map_ofFn, Function.comp_def, Tag.weight, h]
  exact List.ofFn_get l

theorem tags_append (s t : List (C × Tag D I)) :
    tags (s ++ t) = tags s + tags t := by
  simp only [tags, map_append, Multiset.coe_add]

theorem boundary_cons (s : RawSide Q G C D I) (w : List (RawSide Q G C D I)) :
    boundaryTags (s :: w) = tags s.marks + boundaryTags w := by
  simp only [boundaryTags, tags, flatMap_cons, Multiset.coe_add]

theorem row_cons (l : List (C × Tag D I)) (ls : List (List (C × Tag D I))) :
    rowTags (l :: ls) = tags l + rowTags ls := by
  simp only [rowTags, map_cons, sum_cons]

/-- The coset list underlying an edge is unchanged by evaluating weights. -/
theorem signed_fst (F : D → ℝ) (A : I → ℝ) (l : List (C × Tag D I)) :
    (signed F A l).map Prod.fst = l.map Prod.fst := by
  simp [signed, Function.comp_def]

variable [Group G] [MulAction G C] [DecidableEq C] [Group Q]

theorem incoming_signed (M : Marking G C B) {b : G} {t : List (C × D)}
    {F : D → ℝ} {A : I → ℝ} (h : signed F A (outgoing t) = M.marks 1 b) :
    signed F A (incoming t) = M.marks b 1 := by
  rw [M.reverse 1 b, ← h]
  simp only [signed, outgoing, incoming, map_map, map_reverse, Function.comp_def, Tag.weight]

/-- A strip of triangles before the incidence graph is recovered. -/
inductive Sweep (M : Marking G C B) (p : Q →* G) (F : D → ℝ) (A : I → ℝ) :
    Q → List (C × D) → List (RawSide Q G C D I) → List (List (C × Tag D I)) → Prop where
  | nil {z : Q} (close : p z = 1) : Sweep M p F A z [] [] []
  | cons {z : Q} {r t : List (C × D)} {s : RawSide Q G C D I}
      {w : List (RawSide Q G C D I)} {rows : List (List (C × Tag D I))}
      (start : s.start = p z)
      (rad : signed F A (outgoing r) = M.marks 1 (p z))
      (side : signed F A s.marks = M.marks (p z) (p (z * s.label)))
      (tail : Sweep M p F A (z * s.label) t w rows) :
      Sweep M p F A z r (s :: w) ((outgoing r ++ s.marks ++ incoming t) :: rows)

namespace Sweep
variable {M : Marking G C B} {p : Q →* G} {F : D → ℝ} {A : I → ℝ} {z : Q}
  {r : List (C × D)} {w : List (RawSide Q G C D I)} {rows : List (List (C × Tag D I))}

theorem forward (h : Sweep M p F A z r w rows) : signed F A (outgoing r) = M.marks 1 (p z) := by
  cases h with
  | nil close => rw [close, M.self]; rfl
  | cons _ rad _ _ => exact rad

theorem size (h : Sweep M p F A z r w rows) : rows.length = w.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => exact congrArg Nat.succ ih

theorem area (h : Sweep M p F A z r w rows) :
    ∀ l ∈ rows, (∑ x ∈ support l, |weightAt F A l x|) ≤ B := by
  induction h with
  | nil => simp
  | @cons z r t s w rows _ rad side tail ih =>
    intro l hl
    rcases mem_cons.mp hl with rfl | hl
    · apply weight_bound_of_triangle _ (M.triangle 1 (p z) (p (z * s.label)))
      have hi := incoming_signed M tail.forward
      simp only [signed, map_append] at rad side hi ⊢
      rw [rad, side, hi]
    · exact ih l hl

theorem strip {k : List ℤ} {n : ℝ} {g : ℕ} [Fintype D]
    (net : WeightedFan C D k n B g) {A : Fin k.length → ℝ}
    {w : List (RawSide Q G C D (Fin k.length))}
    {rows : List (List (C × Tag D (Fin k.length)))}
    (h : Sweep M p F A z r w rows)
    (hi : ∀ l ∈ rows, LocalIncidence net.network l) :
    Strip net.network p M.d M.δ z r w := by
  induction h with
  | nil _ => exact .nil _
  | @cons z r t s w rows start rad side tail ih =>
    refine .cons (t := t) start ?_ ?_ ?_ (hi _ (mem_cons_self ..)) ?_
    · change OrderedSide M.d M.δ 1 s.start (r.map Prod.fst)
      have hh := congrArg (List.map Prod.fst) rad
      rw [signed_fst] at hh
      simp only [outgoing, map_map, Function.comp_def] at hh
      rw [start, hh]
      exact M.ordered _ _
    · change OrderedSide M.d M.δ s.start (p (z * s.label)) (s.marks.map Prod.fst)
      have hh := congrArg (List.map Prod.fst) side
      rw [signed_fst] at hh
      rw [start, hh]
      exact M.ordered _ _
    · change OrderedSide M.d M.δ (p (z * s.label)) 1 (t.reverse.map Prod.fst)
      have hh := congrArg (List.map Prod.fst) (incoming_signed M tail.forward)
      rw [signed_fst] at hh
      simp only [incoming, map_map, Function.comp_def] at hh
      rw [hh]
      exact M.ordered _ _
    · exact ih (fun l hl => hi l (mem_cons_of_mem _ hl))

end Sweep

/- Adding one row pairs the incoming tags of the next radial side with
the tags already present in the remaining rows. -/
omit [Group Q] [Group G] [MulAction G C] [DecidableEq C] in
private theorem extend_coverage {R S : Type} [Fintype R] [Fintype S]
    {r t : List (C × D)} {s : RawSide Q G C D I} {w : List (RawSide Q G C D I)}
    {rows : List (List (C × Tag D I))} {e : R ⊕ S → D}
    (hr : tags (outgoing r) + tags (incoming r) = ends I (e ∘ Sum.inl))
    (ht : rowTags rows + tags (incoming t) = boundaryTags w + ends I (e ∘ Sum.inr)) :
    rowTags ((outgoing r ++ s.marks ++ incoming t) :: rows) + tags (incoming r) =
      boundaryTags (s :: w) + ends I e := by
  rw [row_cons, tags_append, tags_append, boundary_cons, ends_sum, ← hr]
  calc
    _ = tags s.marks + (rowTags rows + tags (incoming t)) +
        (tags (outgoing r) + tags (incoming r)) := by ac_rfl
    _ = _ := by rw [ht]; ac_rfl

/-- All prefix marks are indexed before any incidence graph is chosen.
The initial radial side is allowed to be nonempty in the induction. Its
incoming tags, when included on the left, account for exactly the ends
missing from the strip. -/
theorem sweep_exists (M : Marking G C B) (p : Q →* G) (z : Q) (ls : List Q)
    (close : p (z * ls.prod) = 1) :
    ∃ (R : Type) (_ : Fintype R) (F₀ : R → ℝ),
      ∀ (D I : Type) (e : R → D) (F : D → ℝ) (A : I → ℝ), (∀ j, F (e j) = F₀ j) →
      ∀ w : List (RawSide Q G C D I), w.map RawSide.label = ls → Walk M p F A (p z) w →
      ∃ (r : List (C × D)) (rows : List (List (C × Tag D I))),
        Sweep M p F A z r w rows ∧
        rowTags rows + tags (incoming r) = boundaryTags w + ends I e := by
  induction ls generalizing z with
  | nil =>
    refine ⟨Fin 0, inferInstance, fun _ => 0, ?_⟩
    intro D I e F A _ w hw _
    have hw' : w = [] := by simpa using hw
    subst w
    refine ⟨[], [], .nil (by simpa using close), ?_⟩
    simp [rowTags, tags, incoming, boundaryTags, ends]
  | cons x ls ih =>
    have htail : p (z * x * ls.prod) = 1 := by simpa [mul_assoc] using close
    obtain ⟨R, inst, F₀, tail⟩ := ih (z * x) htail
    let l := M.marks 1 (p z)
    refine ⟨Fin l.length ⊕ R, inferInstance,
      Sum.elim (fun i => (l.get i).2) F₀, ?_⟩
    intro D I e F A hF w hw hwalk
    cases w with
    | nil => simp at hw
    | cons s w =>
      obtain ⟨rfl, hwrest⟩ := List.cons.inj hw
      cases hwalk with
      | cons hstart hmarks hwlk =>
        rw [← map_mul] at hmarks hwlk
        obtain ⟨t, rows, hs, hc⟩ := tail D I (e ∘ Sum.inr) F A
          (fun j => hF (.inr j)) w hwrest hwlk
        let r := radial l (e ∘ Sum.inl)
        have hr : signed F A (outgoing r) = M.marks 1 (p z) :=
          radial_signed l (e ∘ Sum.inl) F A (fun i => hF (.inl i))
        exact ⟨r, _, .cons hstart hr hmarks hs,
          extend_coverage (e := e) (radial_ends l (e ∘ Sum.inl)) hc⟩

end K2148.Marking
