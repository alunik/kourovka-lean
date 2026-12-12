import K2180.Dispatch
import K2180.GenericSetup
import K2180.WitnessEntrance

/-! Physical charts for the two kinds of storage and the new free slot. -/
namespace K2180.Arena.Entrance
open Local Windows Recursion Recursion.Child Set
open Transport (Aligned Markers)
noncomputable section
variable {A : Base.Alphabet} {B : Stage A} {z : State A B.C B.α} {w : Word A.d}
  (D : Entrance B z w) (M : Markers D.P) (F : Partition D.P.V (4*M.working))

abbrev exitChart := (Chart.whole D.u).comp D.G.root
abbrev X := D.y.port.comp D.G.root
abbrev O := D.y.port.comp D.exitChart

theorem k_large : 2 < (D.P.k:ℝ) := by
  linarith [Generic.scale D.P D.large,D.hH,D.hR]

theorem k_pos : 0 < D.P.k := by
  exact_mod_cast (show 0 < (D.P.k:ℝ) by linarith [D.k_large])

theorem port_bound (x : ℝ) : D.y.port x ∈ Icc (-2:ℝ) 2 := by
  have hx : D.y.port x ∈ D.y.m.π ⁻¹' Ioo 0 1 := by
    rw [← D.y.macro_range]; exact mem_range_self x
  obtain ⟨a,b⟩ := abs_le.mp (Windows.bounded D.y.m (D.y.port x))
  constructor <;> linarith [hx.1,hx.2]

theorem port_inside : Inside (zone D.P) D.y.port :=
  ⟨-2,2,Icc_subset_Ioo (neg_lt_neg D.k_large) D.k_large,D.port_bound⟩

theorem input_finite : LocallyFinite fun p => range (position D.P.U D.X p) :=
  position_finite _ 2 (fun x => abs_le.mpr (D.port_bound _))

theorem output_finite : LocallyFinite fun p => range (position D.P.U D.O p) :=
  position_finite _ 2 (fun x => abs_le.mpr (D.port_bound _))

theorem facing {c : Chart} (h : StrictMono c) :
    Aligned D.y.port ((D.y.port.comp c).comp (spare 0)) := by
  rcases D.y.port.sign with a|a
  · exact Or.inl ⟨a,(a.comp h).comp (spare_mono 0)⟩
  exact Or.inr ⟨a,(a.comp_strictMono h).comp_strictMono (spare_mono 0)⟩

theorem envelope :
    ∃ Y : Chart, D.Covers Y ∧ Inside (zone D.P) Y ∧ Aligned Y (D.O.comp bandChart) := by
  let a := Witness.radius D
  have ha : 0 < a := Witness.pos D
  have k : a < (D.P.k:ℝ) := by unfold a Witness.radius; linarith [D.k_large]
  have b : D.size < a := by
    unfold a Witness.radius size
    linarith [Generic.scale D.P D.large,D.hH,D.hR]
  let c := Chart.interval (-a) a (neg_lt_self ha)
  have e : range c = Ioo (-a) a := Chart.interval_range _ _ _
  have h : D.Covers c := by unfold Covers; rw [e]; exact Icc_subset_Ioo (neg_lt_neg b) b
  have l : ∀ x, c x ∈ Icc (-a) a := fun x => Ioo_subset_Icc_self (Chart.interval_mem _ _ _ x)
  have s : Icc (-a) a ⊆ zone D.P := Icc_subset_Ioo (neg_lt_neg k) k
  have m : StrictMono c := interval_mono _ _ _
  rcases (D.O.comp bandChart).sign with f|f
  · exact ⟨c,h,⟨-a,a,s,l⟩,Or.inl ⟨m,f⟩⟩
  refine ⟨c.flip,?_,⟨-a,a,s,fun x => l (-x)⟩,Or.inr ⟨fun _ _ e => m (neg_lt_neg e),f⟩⟩
  intro x hx
  obtain ⟨y,hy⟩ := h hx
  exact ⟨-y,by simpa using hy⟩

theorem route : ∃ Y : Chart, D.Covers Y ∧ Separated (position D.P.U Y) ∧
    Nonempty (Dispatch M F D.y D.X D.O Y) := by
  obtain ⟨Y,h,hY,a⟩ := D.envelope
  exact ⟨Y,h,position_sep (zone_sep _ D.k_pos) hY.sub,
    dispatch M F D.y D.hy (D.port_inside.comp _) (D.port_inside.comp _) hY D.port_inside
      (D.facing D.root_mono) (D.facing (D.u.strictMono.comp D.root_mono)) a⟩

#print axioms route
end
end K2180.Arena.Entrance
