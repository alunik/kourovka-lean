import K2148.LiftGraph
import K2148.Radial
import K2148.Loss

/-!
# Rows of a fan with free boundary marks

A row still contributes one node per coset. The unmatched ends of the
free sides are stored at the extra vertex, represented by `none`.
-/

noncomputable section
namespace K2148.Marking
open Correction

variable {C D I G Q : Type} [DecidableEq C] {B n : ℝ} {k : List ℤ}

section
variable [Fintype D]

private abbrev RowNodes (rows : List (List (C × Tag D I))) :=
  Σ t : Fin rows.length, ↥(support (rows.get t))

private def marksAt (rows : List (List (C × Tag D I)))
    (extra : Multiset (Tag D I)) : Option (RowNodes rows) → Multiset (Tag D I)
  | none => extra
  | some v => tagsAt v.2.val (rows.get v.1)

omit [Fintype D] in
private theorem sum_marksAt (rows : List (List (C × Tag D I))) (extra : Multiset (Tag D I)) :
    (∑ v, marksAt rows extra v) = extra + rowTags rows := by
  rw [Fintype.sum_option, Fintype.sum_sigma, rowTags,
    ← Fin.sum_univ_fun_getElem rows tags]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  have h := row_partition (rows.get t)
  rw [← Finset.sum_attach] at h
  exact h

omit [Fintype D] in
private theorem sum_rows (rows : List (List (C × Tag D I))) (F : D → ℝ) (A : I → ℝ)
    (W : Option (RowNodes rows) → ℝ)
    (hw : ∀ v : RowNodes rows, W (some v) = weightAt F A (rows.get v.1) v.2.val)
    (area : ∀ l ∈ rows, (∑ x ∈ support l, |weightAt F A l x|) ≤ B) :
    (∑ v, if v = none then 0 else |W v|) ≤ (rows.length : ℝ) * B := by
  rw [Fintype.sum_option]
  simp only [ite_true, Option.some_ne_none, ite_false, zero_add, hw]
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ _t : Fin rows.length, B := by
      apply Finset.sum_le_sum
      intro t _
      have h := area _ (rows.get_mem t)
      rw [← Finset.sum_attach] at h
      exact h
    _ = _ := by simp

/-- Minimality under the corrections that balance at each coset of each
row forces a bound on all the terminal weights. -/
theorem rows_bound (F : D → ℝ) (rows : List (List (C × Tag D (Fin k.length))))
    (extra : Multiset (Tag D (Fin k.length)))
    (cover : extra + rowTags rows = totalTags D (Fin k.length))
    (area : ∀ l ∈ rows,
      (∑ x ∈ support l, |weightAt F (fun i => n * (k.get i : ℝ)) l x|) ≤ B)
    (hm : ∀ (f : D → ℤ) (a : Fin k.length → ℤ),
      (∀ l ∈ rows, ∀ x : C, total (evalMarks f a l) x = 0) → ∀ i, k.get i + a i ≠ 0)
    (hn : 0 ≤ n) :
    n * (k.map fun a : ℤ => |(a : ℝ)|).sum ≤ (rows.length : ℝ) * B := by
  classical
  let V := Option (RowNodes rows)
  obtain ⟨loc, hl⟩ := locate_tags (marksAt rows extra) ((sum_marksAt rows extra).trans cover)
  let src : D → V := fun e => loc (.outEdge e)
  let dst : D → V := fun e => loc (.inEdge e)
  let term : Fin k.length → V := fun i => loc (.terminal i)
  let W (v : V) := diagramDiv src dst F v + diagramTerm k n term v
  let cost := ∑ v, |W v|
  have hcost : 0 ≤ cost := Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- The bound counting all vertices is only used to package a network.
  -- The next estimate ignores the charge at the extra vertex.
  let net : Network k n cost 1 := {
    Node := V
    Edge := D
    src := src
    dst := dst
    terminal := term
    weight := F
    nodeBound := by
      change cost ≤ cost * _
      exact le_mul_of_one_le_right hcost (by
        have h : (0 : ℝ) ≤ k.length := by positivity
        norm_num
        linarith) }
  have hmin : ∀ f a, net.BalancedAway none f a → ∀ i, k.get i + a i ≠ 0 := by
    intro f a hbal
    apply hm f a
    intro l hl' x
    obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hl'
    rw [total_evalMarks]
    by_cases hx : x ∈ support (rows.get t)
    · let v : V := some ⟨t, x, hx⟩
      change ((marksAt rows extra v).map (Tag.value f a)).sum = 0
      rw [hl v]
      change ((nodeTags net v).map (Tag.value f a)).sum = 0
      rw [nodeTags_sum]
      exact hbal v (by simp [v])
    · rw [tagsAt_absent hx]
      simp
  refine (net.estimate_away none hmin hn).trans (sum_rows rows F _ W ?_ area)
  intro v
  unfold weightAt
  change W (some v) = ((marksAt rows extra (some v)).map _).sum
  rw [hl, incident_weight]
  rfl

end

section
variable [Group Q] [Group G] [MulAction G C]
  {M : Marking G C B} {p : Q →* G} {F : D → ℝ} {A : I → ℝ} {z : Q}
  {r : List (C × D)} {w : List (RawSide Q G C D I)} {rows : List (List (C × Tag D I))}

/-- Balancing each row is sufficient to transport all the corrected
labels in the sweep, independently of the extra vertex. -/
theorem Sweep.fan_of_totals (h : Sweep M p F A z r w rows) (f : D → ℤ) (a : I → ℤ)
    (hb : ∀ l ∈ rows, ∀ x, total (evalMarks f a l) x = 0) :
    Fan p M.d M.δ z (evalRadial f r) (w.map (RawSide.eval f a)) := by
  induction h with
  | nil => exact .nil _
  | @cons z r t s w rows start rad side tail ih =>
    rw [List.map_cons]
    refine .cons (t := evalRadial f t) start ?_ ?_ ?_ ?_ ?_
    · have hh := congrArg (List.map Prod.fst) rad
      rw [signed_fst] at hh
      simp only [outgoing, List.map_map, Function.comp_def] at hh
      simpa only [RawSide.eval, evalRadial, List.map_map, Function.comp_def, start, hh]
        using M.ordered 1 (p z)
    · have hh := congrArg (List.map Prod.fst) side
      rw [signed_fst] at hh
      simpa only [RawSide.eval, List.map_map, Function.comp_def, start, hh]
        using M.ordered (p z) (p (z * s.label))
    · have hh := congrArg (List.map Prod.fst) (incoming_signed M tail.forward)
      rw [signed_fst] at hh
      simp only [incoming, List.map_map, Function.comp_def] at hh
      simpa only [RawSide.eval, backwards, evalRadial, List.map_map, List.map_reverse,
        Function.comp_def, ← hh] using M.ordered (p (z * s.label)) 1
    · intro v
      simpa [RawSide.eval, evalMarks, outgoing, incoming, Tag.value, evalRadial,
        backwards, Function.comp_def] using hb _ (List.mem_cons_self ..) v
    · exact ih (fun l hl => hb l (List.mem_cons_of_mem _ hl))

end
end K2148.Marking
