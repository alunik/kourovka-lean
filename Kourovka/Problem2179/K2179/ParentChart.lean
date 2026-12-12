import K2179.Pieces
import K2179.Stretch
import K2179.Corrections

/-! A whole parent as a binary chart. The physical chart always starts
on the left, whereas the local chart starts at the signed initial cut. -/
namespace K2179.Spacing.Selection
open K2179.Rotations (Tree)
open K2179.Localized (chart)
open K2179.DyadicPL (Chart Global)
open K2179.Charts (dyad)
open K2179.Recurrence
noncomputable section
variable {P : ℤ → Prop} {D z : ℝ} {k : ℕ} (L : Selection P D)

def origin (i : L.ParentId) := L.start i / 2
def tree (i : L.ParentId) := Tree.comb (L.radius i).toNat
def physical (i : L.ParentId) := Stretch.chart (L.tree i) (L.origin i)

theorem origin_eq (i : L.ParentId) : (L.origin i : ℝ) = coord (L.start i) :=
  (coord_integer (L.cuts.even _ (L.next i).1)).symm

theorem tree_length (i : L.ParentId) : ((L.tree i).leaves.length : ℤ) = L.radius i := by
  have hi := L.radius_pos i
  rw [tree,Stretch.comb_length _ (by omega)]
  omega

theorem end_eq (i : L.ParentId) :
    ((L.origin i + (L.tree i).leaves.length : ℤ) : ℝ) = coord (L.stop i) := by
  rw [L.tree_length,Int.cast_add,L.origin_eq]
  simp only [coord,start,stop,Int.cast_add,Int.cast_sub]
  ring

theorem chart_interval (i : L.ParentId) (x : ℝ) :
    chart (L.anchor i) x ∈ (L.region i).carrier ↔ x ∈ Set.Icc 0 (L.radius i : ℝ) := by
  rw [L.chart_anchor]
  simp only [region,Barriers.Tile.carrier,Set.mem_Icc,coord,start,stop,Int.cast_sub,Int.cast_add,
    Stages.frame]
  split <;> constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

theorem chart_onto (i : L.ParentId) (y : ℝ) :
    ∃ x, chart (L.anchor i) x = y := by
  exact ⟨_,Corrections.frame_unframe ((L.anchor i).1 : ℝ) (L.anchor i).2 y⟩

theorem chart_inj (i : L.ParentId) : Function.Injective (chart (L.anchor i)) :=
  Corrections.frame_injective _ _

def localChart (i : L.ParentId) : Line :=
  if ternary i.val then Stretch.affine 0 (-coord (L.start i)) * (L.physical i).j
  else Stretch.affine 0 (coord (L.stop i) - 1) * Corrections.place 1 false (L.physical i).j

theorem localChart_pl (i : L.ParentId) : Global (L.localChart i) := by
  unfold localChart
  split
  · exact (Stretch.affine_global _ (dyad.neg_mem (coord_dyadic _))).mul (L.physical i).pl
  · exact (Stretch.affine_global _ (dyad.sub_mem (coord_dyadic _) dyad.one_mem)).mul
      (Corrections.place_global dyad.one_mem _ (L.physical i).pl)

theorem localChart_value (i : L.ParentId) (x : ℝ) :
    L.localChart i x = if ternary i.val then (L.physical i).j x - coord (L.start i)
      else coord (L.stop i) - (L.physical i).j (1-x) := by
  unfold localChart
  split
  · change (2 : ℝ)^(0 : ℤ) * _ + _ = _
    rw [zpow_zero,one_mul,sub_eq_add_neg]
    rfl
  · change (2 : ℝ)^(0 : ℤ) * (1 + -((L.physical i).j (1-x))) + _ = _
    rw [zpow_zero]
    ring

theorem local_spec (i : L.ParentId) :
    Chart (L.localChart i) 0 1 0 (L.radius i) := by
  have e : coord (L.stop i) - coord (L.start i) = (L.radius i : ℝ) := by
    simp only [coord,start,stop,Int.cast_add,Int.cast_sub]
    ring
  refine ⟨L.localChart_pl i _ _,?_,?_⟩
  · rw [L.localChart_value,sub_zero,(L.physical i).zero,(L.physical i).one,L.origin_eq,L.end_eq]
    simp
  · rw [L.localChart_value,sub_self,(L.physical i).one,(L.physical i).zero,L.origin_eq,L.end_eq]
    simp [e]

theorem local_read (i : L.ParentId) (x : Insert.X) :
    chart (L.anchor i) (L.localChart i (Split.value x)) =
      (L.physical i).read (ternary i.val) x := by
  rw [L.chart_anchor,L.localChart_value]
  cases h : ternary i.val <;>
    simp only [Stages.frame,h, Bool.false_eq_true,ite_false,ite_true,Stretch.Chart.read,
      Stretch.oriented,Split.value_mirror,coord,start,stop,Int.cast_add,Int.cast_sub] <;> ring

theorem boundary_interval (i : L.ParentId) (b : Bool) (x : ℝ) :
    chart (L.anchor i) x ∈ (L.boundary (L.face i b)).carrier ↔
    x ∈ Set.Icc ((if b then (L.radius i : ℝ) else 0) - 3*D)
      ((if b then (L.radius i : ℝ) else 0) + 3*D) := by
  simp only [boundary,Barriers.around,Barriers.Tile.carrier,Set.mem_Icc,← L.chart_face i b,
    Localized.chart]
  split_ifs <;> constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

#print axioms local_spec
#print axioms local_read
#print axioms boundary_interval
end
end K2179.Spacing.Selection
