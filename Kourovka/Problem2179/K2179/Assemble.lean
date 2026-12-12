import K2179.Marks
import K2179.Moves
import K2179.Pieces
import K2179.Retention

/-!
# A deployment on the actual oriented charts

For each parent colour, the U mark supplies the storage addresses and
the V mark reads the controller. A common dyadic chart encloses storage
and all three targets. Its closed image lies inside the larger window
on which the occurrences of that colour are separated.
-/

namespace K2179.Stages

open K2179.Spacing K2179.Units
open K2179.Insert (X OnBox parallel perm)
open K2179.Access (Inside)
open K2179.Letters (Targets)
open K2179.Words (coordinate)
open K2179.Charts (dyad)
noncomputable section

variable {A : Alphabet} {G : Grid} {g : K2179.Word A.d} {k : ℕ}
variable (p : A.Prepared G g) {L : Selection p.P (p.D : ℝ)}
variable (T : L.Types k (5 * (p.D : ℝ))) (hk : p.R ≤ k)
variable (Y : T.Color → Option Bool → Line)
    (hY : ∀ c t, Inside (-4 * (p.D : ℝ)) (T.width c + 4 * (p.D : ℝ)) (Y c t))

private structure MarkPair (G : Grid) (C : Set Localized.Site) (w : ℝ) (owner : C → ℤ) where
  input : Line
  output : Line
  left : Inside 0 w input
  right : Inside 0 w output
  reads : ∀ (q : Values) (x : C) (a : X), G.extra q (coordinate C input (x,a)) =
    coordinate C output (x,(q (owner x)).val false a)

/-- Use the actual site subtype as the index type. The equivalence simply
recovers the parent for a given site. -/
private def markPair (c : T.Color) (b : Bool) :
    MarkPair G (T.C c) (T.width c) (fun x => L.centre (((T.equiv c).symm x).val, b)) :=
  Classical.choice (by
    obtain ⟨u,v,hu,hv,h⟩ := T.mark_charts p.tiling hk c b
    refine ⟨⟨u,v,hu,hv,?_⟩⟩
    intro q x a
    have he := h ((T.equiv c).symm x).val ((T.equiv c).symm x).property q a
    rw [T.anchor_symm] at he
    exact he)

private structure Enclosure (D w : ℝ) where
  j : Line
  outer : Inside (-(5 * D)) (w + 5 * D) j
  left : j 0 = -4 * D
  right : j 1 = w + 4 * D

private def enclosure (c : T.Color) : Enclosure p.D (T.width c) :=
  Classical.choice (by
    have pos := p.radius_pos
    have hw := T.width_pos c
    have hl : -4 * (p.D : ℝ) ∈ dyad := dyad.mul_mem (by simp) (by simp)
    have hr : T.width c + 4 * (p.D : ℝ) ∈ dyad :=
      dyad.add_mem (T.width_dyadic c) (dyad.mul_mem (by simp) (by simp))
    obtain ⟨j, _, hj⟩ := DyadicPL.chart_exists dyad.zero_mem dyad.one_mem hl hr
      zero_lt_one (by linarith)
    exact ⟨⟨j, Inside.of_chart hj (by linarith) (by linarith), hj.left, hj.right⟩⟩)

private theorem outer_mark {D w : ℝ} {u : Line} (hd : 0 < D) (h : Inside 0 w u) :
    Inside (-(5 * D)) (w + 5 * D) u :=
  ⟨h.pl, by linarith [h.left], by linarith [h.right]⟩

private theorem Enclosure.storage {D w : ℝ} {u : Line} (e : Enclosure D w)
    (hd : 0 < D) (h : Inside 0 w u) : Inside (e.j 0) (e.j 1) u := by
  rw [e.left, e.right]
  exact ⟨h.pl, by linarith [h.left], by linarith [h.right]⟩

private theorem Enclosure.target {D w : ℝ} {u : Line} (e : Enclosure D w)
    (h : Inside (-4 * D) (w + 4 * D) u) : Inside (e.j 0) (e.j 1) u := by
  rwa [e.left, e.right]

private def mountedStation (c : T.Color) : Station (Option Bool) A.d :=
  let u := markPair p T hk c true
  let v := markPair p T hk c false
  let e := enclosure p T c
  Access.station A (T.rule c) (T.sep c)
    (outer_mark p.radius_pos u.left) (outer_mark p.radius_pos u.right) e.outer
    (e.storage p.radius_pos v.left) (e.storage p.radius_pos v.right)
    (targets := Y c) (fun t => e.target (hY c t))

private theorem mounted_ready (c : T.Color) (i j : Sep.Word) (q : Values)
    (h : ∀ x : T.C c, q (L.centre (((T.equiv c).symm x).val,true)) =
      ((mountedStation p T hk Y hY c).controller i j).val) :
    (mountedStation p T hk Y hY c).Ready (A.tuple G q) (A.index none) i j := by
  let u := markPair p T hk c true
  let v := markPair p T hk c false
  let e := enclosure p T c
  have read : Access.Reads (T.C c) u.input u.output
      ((mountedStation p T hk Y hY c).controller i j).val (A.tuple G q (A.index none)) := by
    intro x a
    rw [A.extra, u.reads, h x]
  exact Access.station_ready A (T.rule c) (T.sep c)
    (outer_mark p.radius_pos u.left) (outer_mark p.radius_pos u.right) e.outer
    (e.storage p.radius_pos v.left) (e.storage p.radius_pos v.right)
    (targets := Y c) (fun t => e.target (hY c t)) i j (Words.agrees_tuple A G q) read

/-- The colour, ordered layers, parent map, site subtypes and output
coordinates are the concrete objects of the spatial factorization. -/
def assemble : Deployment p L T.Color (Option Bool) where
  color := T.color
  local_color := ⟨T.r, fun _ _ he => Subtype.ext he⟩
  T := mountedStation p T hk Y hY
  atParent c x := ((T.equiv c).symm x).val
  same c x := ((T.equiv c).symm x).property
  layers := T.sequence
  storage c q x a := (markPair p T hk c false).reads q x a
  controller := mounted_ready p T hk Y hY

theorem assemble_color : (assemble p T hk Y hY).color = T.color := rfl

theorem assemble_sites (c : T.Color) :
    ((assemble p T hk Y hY).T c).I = ↥(T.C c) := rfl

theorem assemble_target (c : T.Color) (t : Option Bool) :
    ((assemble p T hk Y hY).T c).target t = coordinate (T.C c) (Y c t) := rfl

theorem assemble_parent (c : T.Color) (x : T.C c) :
    (assemble p T hk Y hY).atParent c x = ((T.equiv c).symm x).val := rfl

theorem assemble_layers : (assemble p T hk Y hY).layers = T.sequence := rfl

include hk hY in
/-- Once the concrete chart actions have been factored in the displayed
order, retention and the station scripts produce one fixed word list
working for every positive exponent. -/
theorem assemble_step
    (h : ∀ N : ℕ, 0 < N → ∃ F : T.Color → Targets (Option Bool) Supply,
      ∀ (u : L.ParentId → Parameter) (z : T.Color → Supply),
      ∃ y : T.Color × Option Bool → Line,
        K2179.eval (A.tuple G (L.write p.q (assignment (p := p) L u (z ∘ T.color)))) g ^ N =
          (T.sequence.map y).prod ∧
        ∀ l : T.Color × Option Bool,
          OnBox (y l).toEquiv (coordinate (T.C l.1) (Y l.1 l.2))
            (parallel (fun x : T.C l.1 =>
              perm ((F l.1).valid l.2 (z l.1) _ (u ((T.equiv l.1).symm x).val).property)))) :
    ∃ ps, ∀ N, 0 < N → Nonempty (Readout.Layout (A.index none) A.stages (A.stage G) g N ps) :=
  (assemble p T hk Y hY).step (retention p L) h

#print axioms assemble
#print axioms assemble_target
#print axioms assemble_step

end
end K2179.Stages
