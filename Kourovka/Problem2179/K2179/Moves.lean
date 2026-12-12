import K2179.Access
import K2179.Station

/-!
# Stations on oriented charts

The input and output shifts and the transport are compactly supported
inside one common chart. Pulling them back to the unit interval gives
three Thompson maps per index. The scripts of Access.lean read them from
one controller parameter chosen after the two deep prefixes are known.
-/

namespace K2179.Access

open K2179.Words K2179.DyadicPL K2179.Recurrence K2179.LocalRules
open K2179.Stages (Alphabet Station)
open K2179.Localized (Site Separated Supported Placed)
open K2179.Insert (X OnBox parallel S put)

noncomputable section

variable {l r : ℝ} {u v U V Y T f : Line} {C : Set Site} {n : ℕ}
variable {τ : Type}

/-- Pullback requires PL only on the actual unit chart. -/
theorem pullback (ht : Inside l r T) (hf : PL f (T 0) (T 1))
    (sf : Supported (Set.Ioo (T 0) (T 1)) f) :
    ∃ q : Split.orderPerm, q.val ∈ Rotations.F ∧ Split.onChart T q = f := by
  let g := T⁻¹ * f * T
  have h : Chart f (T 0) (T 1) (T 0) (T 1) :=
    ⟨hf, sf _ (fun h => lt_irrefl _ h.1), sf _ (fun h => lt_irrefl _ h.2)⟩
  have hg : PL g 0 1 := ((ht.chart.symm.comp h).comp ht.chart).pl
  have sg : Supported (Set.Ioo 0 1) g := by
    intro x hx
    change T.symm (f (T x)) = x
    rw [sf _ (fun h => hx ⟨T.lt_iff_lt.mp h.1,T.lt_iff_lt.mp h.2⟩), T.symm_apply_apply]
  obtain ⟨q, hq, he⟩ := unit_realization hg sg
  refine ⟨q,hq,?_⟩
  change T * Split.toLine q * T⁻¹ = f
  rw [he]
  unfold g
  group

theorem placed_move (A : Alphabet) (hw : WindowRule ternary n C)
    (sep : Separated C (Set.Ioo l r)) (ht : Inside l r T)
    (hf : Global f) (sf : Supported (Set.Ioo (T 0) (T 1)) f) :
    ∃ h : Rotations.F, ∃ y : Line, Represents C T h y ∧
      Placed C (Set.Icc (T 0) (T 1)) f y := by
  have sub : Set.Icc (T 0) (T 1) ⊆ Set.Ioo l r :=
    fun _ hx => ⟨ht.left.trans_le hx.1, hx.2.trans_lt ht.right⟩
  have sep' : Separated C (Set.Icc (T 0) (T 1)) :=
    fun p hp q hq x hx z hz => sep p hp q hq x (sub hx) z (sub hz)
  have sf' : Supported (Set.Icc (T 0) (T 1)) f :=
    fun x hx => sf _ (fun h => hx ⟨h.1.le,h.2.le⟩)
  obtain ⟨y, _, pl⟩ := Localized.mem_realized.mp
    (LongWindow.on_closed ternary_quasiPeriodic A.generators hw sep' hf sf')
  obtain ⟨q, hq, rfl⟩ := pullback ht (hf _ _) sf
  exact ⟨⟨q.val,hq⟩,y,placed_box pl Set.Subset.rfl,pl⟩

theorem action_move (A : Alphabet) (hw : WindowRule ternary n C)
    (sep : Separated C (Set.Ioo l r)) (ht : Inside l r T)
    (hu : Inside (T 0) (T 1) U) {q : Split.orderPerm} (hq : q.val ∈ Rotations.F) :
    ∃ h : Rotations.F, ∃ y : Line, Represents C T h y ∧
      OnBox y.toEquiv (coordinate C U) (parallel (fun _ => q.val)) := by
  have hs : Supported (Set.Ioo (T 0) (T 1)) (Split.onChart U q) :=
    fun x hx => chart_support hu.chart q x
      (fun h => hx ⟨hu.left.trans h.1,h.2.trans hu.right⟩)
  obtain ⟨h,y,rep,pl⟩ := placed_move A hw sep ht
    (chart_global hu.chart hq) hs
  exact ⟨h,y,rep,placed_box pl (Set.Icc_subset_Icc hu.left.le hu.right.le)⟩

theorem shift_move (A : Alphabet) (hw : WindowRule ternary n C)
    (sep : Separated C (Set.Ioo l r)) (ht : Inside l r T)
    (hu : Inside (T 0) (T 1) U) :
    ∃ h : Rotations.F, ∃ y : Line, Represents C T h y ∧
      OnBox y.toEquiv (coordinate C U) (parallel (fun _ => S)) :=
  action_move A hw sep ht hu (q := ⟨S,Static.increasing Rotations.shift_mem⟩) Rotations.shift_mem

theorem transport_move (A : Alphabet) (hw : WindowRule ternary n C)
    (sep : Separated C (Set.Ioo l r)) (ht : Inside l r T)
    (hv : Inside (T 0) (T 1) V) (hy : Inside (T 0) (T 1) Y) :
    ∃ h : Rotations.F, ∃ y : Line, Represents C T h y ∧
      ∀ x : C × X, y (coordinate C V x) = coordinate C Y x := by
  obtain ⟨g,hg,sg,eq,_⟩ := hv.chart.transport hy.chart hv.left hv.right hy.left hy.right
  obtain ⟨h,y,rep,pl⟩ := placed_move A hw sep ht hg sg
  refine ⟨h,y,rep,?_⟩
  rintro ⟨i,x⟩
  have hx := Split.value_bounds x
  have hi := hv.maps (show Split.value x ∈ Set.Icc (0 : ℝ) 1 from hx)
  change y (Localized.chart i.val (V (Split.value x))) =
    Localized.chart i.val (Y (Split.value x))
  rw [pl.inside i.val i.property _ ⟨hi.1.le,hi.2.le⟩,eq _ hx]

def Performs (C : Set Site) (U V Y : Line) (i j : Sep.Word) (m : Slot Line) : Prop :=
  OnBox m.inputShift.toEquiv (Readout.box i (coordinate C U)) (parallel (fun _ => S)) ∧
  OnBox m.outputShift.toEquiv (Readout.box j (coordinate C V)) (parallel (fun _ => S)) ∧
  ∀ x : C × X, m.move (Readout.box j (coordinate C V)
      (x.1,put [true,false] x.2)) = coordinate C Y x

theorem moves (A : Alphabet) (hw : WindowRule ternary n C)
    (sep : Separated C (Set.Ioo l r)) (ht : Inside l r T)
    (hU : Inside (T 0) (T 1) U) (hV : Inside (T 0) (T 1) V)
    (hY : Inside (T 0) (T 1) Y) (i j : Sep.Word) :
    ∃ h : Slot Rotations.F, ∃ m : Slot Line, Encodes C T h m ∧ Performs C U V Y i j m := by
  obtain ⟨h₁,y₁,e₁,hy₁⟩ := shift_move A hw sep ht (hU.sub i)
  obtain ⟨h₂,y₂,e₂,hy₂⟩ := shift_move A hw sep ht (hV.sub j)
  obtain ⟨h₃,y₃,e₃,hy₃⟩ := transport_move A hw sep ht ((hV.sub j).sub [true,false]) hY
  rw [coordinate_box] at hy₁ hy₂
  refine ⟨⟨h₁,h₂,h₃⟩, ⟨y₁,y₂,y₃⟩, ⟨e₁,e₂,e₃⟩, hy₁, hy₂, ?_⟩
  rintro ⟨t,x⟩
  have he := hy₃ (t,x)
  rw [coordinate_address, coordinate_box] at he
  exact he

/-! ## A single station for every pair of addresses -/

structure ScriptFamily (A : Alphabet) (C : Set Site) (u v U V : Line) (Y : τ → Line) where
  codes : Option τ → Sep.Word
  separated : Insert.Sep codes
  positive : ∀ t, 0 < (codes t).length
  script : τ → Script A.d
  fixed : ∀ t, FixedScript A (script t)
  controller : Sep.Word → Sep.Word → Words.Supply
  ready : ∀ i j s, Agrees A s →
    Reads C u v (controller i j).val (s (A.index none)) →
    ∀ t, ∃ m : Slot Line, Readout.Access s (A.index none) (script t) m ∧
      Performs C U V (Y t) (i ++ codes (some t)) (j ++ codes (some t)) m

section Station

variable [Finite τ] {targets : τ → Line}
variable (A : Alphabet) (hw : WindowRule ternary n C) (sep : Separated C (Set.Ioo l r))
    (hu : Inside l r u) (hv : Inside l r v) (ht : Inside l r T)
    (hU : Inside (T 0) (T 1) U) (hV : Inside (T 0) (T 1) V)
    (hY : ∀ t, Inside (T 0) (T 1) (targets t))

include hw sep hu hv ht hU hV hY in
theorem script_family : Nonempty (ScriptFamily A C u v U V targets) := by
  obtain ⟨d, hd, hl⟩ := codes (Option τ)
  obtain ⟨p, fixed, compile⟩ := scripts A τ hw sep hu hv ht
  have ready (i j : Sep.Word) : ∃ z : Words.Supply, ∀ s, Agrees A s →
      Reads C u v z.val (s (A.index none)) →
      ∀ t, ∃ m : Slot Line, Readout.Access s (A.index none) (p t) m ∧
        Performs C U V (targets t) (i ++ d (some t)) (j ++ d (some t)) m := by
    choose h m hm using fun t => moves A hw sep ht hU hV (hY t)
      (i ++ d (some t)) (j ++ d (some t))
    obtain ⟨z, hz⟩ := compile h
    exact ⟨z, fun s hs hr t => ⟨m t, hz s hs hr t _ (hm t).1, (hm t).2⟩⟩
  choose z hz using ready
  exact ⟨⟨d,hd,hl,p,fixed,z,hz⟩⟩

/-- The index set and each chart of this station are given definitionally.
The scripts come from the fixed words. Only the parameter depends on i,j. -/
def station : Station τ A.d :=
  let F := Classical.choice (script_family A hw sep hu hv ht hU hV hY)
  { I := C
    input := coordinate C U
    output := coordinate C V
    target := fun t => coordinate C (targets t)
    codes := F.codes
    separated := F.separated
    positive := F.positive
    script := F.script
    controller := F.controller }

theorem station_fixed (t : τ) :
    FixedScript A ((station A hw sep hu hv ht hU hV hY).script t) :=
  (Classical.choice (script_family A hw sep hu hv ht hU hV hY)).fixed t

theorem station_ready (i j : Sep.Word) {s : Fin A.d → Line} (hs : Agrees A s)
    (hr : Reads C u v ((station A hw sep hu hv ht hU hV hY).controller i j).val
      (s (A.index none))) :
    (station A hw sep hu hv ht hU hV hY).Ready s (A.index none) i j :=
  (Classical.choice (script_family A hw sep hu hv ht hU hV hY)).ready i j s hs hr

end Station

#print axioms pullback
#print axioms moves
#print axioms script_family
#print axioms station
#print axioms station_fixed
#print axioms station_ready

end
end K2179.Access

