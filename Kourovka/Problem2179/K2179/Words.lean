import K2179.LongWindow
import K2179.Stages
import K2179.ChartExtension

/-!
# Fixed words acting on the selected binary charts

A fixed word contains no occurrence of the moving letter, in either sign.
The same word therefore works for every assignment at every stage.
Binary endpoints may have two names, and the outer charts may be reflected.
-/

namespace K2179.Words

open K2179.Stages K2179.Recurrence K2179.LocalRules K2179.DyadicPL
open K2179.Localized (Site Placed Supported Separated realized)
open K2179.Insert (X S OnBox parallel)

noncomputable section

variable {A : Alphabet} {w v : Word A.d} {s : Fin A.d → Line}
variable {f g j k : Line} {C : Set Site} {I : Set ℝ} {n : ℕ}
variable {a b c d l r : ℝ}

/-- The tuple is allowed to be arbitrary at the moving letter. -/
def Agrees (A : Alphabet) (s : Fin A.d → Line) : Prop :=
  ∀ i, s (A.index (some i)) = A.B i

theorem agrees_tuple (A : Alphabet) (G : Grid) (q : Values) : Agrees A (A.tuple G q) :=
  A.static G q

theorem agrees_stage {U} (hU : U ∈ A.stages) (hs : s ∈ U) : Agrees A s := by
  obtain ⟨G, _, rfl⟩ := hU
  obtain ⟨q, rfl⟩ := hs
  exact agrees_tuple A G q

def Fixed (A : Alphabet) (w : Word A.d) : Prop :=
  ∀ z ∈ w, z.1 ≠ A.index none

theorem Fixed.append (h : Fixed A w) (k : Fixed A v) : Fixed A (w ++ v) := by
  intro z hz
  exact (List.mem_append.mp hz).elim (h z) (k z)

theorem Fixed.inv (h : Fixed A w) : Fixed A (FreeGroup.invRev w) := by
  intro z hz
  rw [FreeGroup.invRev, List.mem_reverse] at hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  exact h y hy

theorem of_closure (A : Alphabet) (hf : f ∈ Subgroup.closure (Set.range A.B)) :
    ∃ w : Word A.d, Fixed A w ∧ ∀ s, Agrees A s → eval s w = f := by
  induction hf using Subgroup.closure_induction with
  | mem f hf =>
    obtain ⟨i, rfl⟩ := hf
    refine ⟨[(A.index (some i), true)], ?_, ?_⟩
    · intro z hz
      obtain rfl := List.mem_singleton.mp hz
      exact fun e => Option.some_ne_none i (A.index.injective e)
    · intro s hs
      simpa [eval] using hs i
  | one => exact ⟨[], by simp [Fixed], by simp [eval]⟩
  | mul f g _ _ ih ik =>
    obtain ⟨u, hu, eu⟩ := ih
    obtain ⟨v, hv, ev⟩ := ik
    refine ⟨u ++ v, hu.append hv, ?_⟩
    intro s hs
    rw [eval_append, eu _ hs, ev _ hs]
  | inv f _ ih =>
    obtain ⟨u, hu, eu⟩ := ih
    refine ⟨FreeGroup.invRev u, hu.inv, ?_⟩
    intro s hs
    rw [eval_inv, eu _ hs]

theorem of_realized (A : Alphabet) (hf : f ∈ realized (Subgroup.closure (Set.range A.B)) C I) :
    ∃ w : Word A.d, Fixed A w ∧ ∀ s, Agrees A s → Placed C I f (eval s w) := by
  obtain ⟨g, hg, pl⟩ := Localized.mem_realized.mp hf
  obtain ⟨w, hw, he⟩ := of_closure A hg
  exact ⟨w, hw, fun s hs => by rw [he _ hs]; exact pl⟩

theorem interval (A : Alphabet) (hw : WindowRule ternary n C)
    (sep : Separated C (Set.Ioo a b)) (hf : Global f) (sf : Supported (Set.Ioo a b) f) :
    ∃ w : Word A.d, Fixed A w ∧ ∀ s, Agrees A s → Placed C (Set.Ioo a b) f (eval s w) :=
  of_realized A (LongWindow.on_interval ternary_quasiPeriodic A.generators hw sep hf sf)

theorem interval_all_stages (A : Alphabet) (hw : WindowRule ternary n C)
    (sep : Separated C (Set.Ioo a b)) (hf : Global f) (sf : Supported (Set.Ioo a b) f) :
    ∃ w : Word A.d, Fixed A w ∧ ∀ G q, Placed C (Set.Ioo a b) f (eval (A.tuple G q) w) := by
  obtain ⟨w, fixed, he⟩ := interval A hw sep hf sf
  exact ⟨w, fixed, fun G q => he _ (agrees_tuple A G q)⟩

/-! ## Placed binary actions -/

/-- Reflected occurrences reverse the entire chart, including its endpoints. -/
def coordinate (C : Set Site) (j : Line) (y : C × X) : ℝ :=
  Localized.chart y.1.val (j (Split.value y.2))

theorem placed_box {p : Split.orderPerm} (pl : Placed C I (Split.onChart j p) g)
    (sub : Set.Icc (j 0) (j 1) ⊆ I) :
    OnBox g.toEquiv (coordinate C j) (parallel (fun _ => p.val)) := by
  constructor
  · rintro ⟨i, x⟩
    have hx := Split.value_bounds x
    have hi : j (Split.value x) ∈ I := sub ⟨j.monotone hx.1, j.monotone hx.2⟩
    change g (Localized.chart i.val (j (Split.value x))) =
      Localized.chart i.val (j (Split.value (p.val x)))
    rw [pl.inside i.val i.property _ hi, Split.onChart_value]
  · intro t ht
    change g t = t
    by_cases hc : t ∈ Localized.region C I
    · obtain ⟨i, hi, z, hz, rfl⟩ := hc
      have hn : z ∉ Set.Icc (j 0) (j 1) := by
        intro h
        have he : j.symm z ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨j.le_symm_apply.mpr h.1, j.symm_apply_le.mpr h.2⟩
        obtain ⟨x, hx⟩ := Split.value_onto he
        apply ht
        refine ⟨(⟨i,hi⟩, x), ?_⟩
        change Localized.chart i z = Localized.chart i (j (Split.value x))
        rw [hx, j.apply_symm_apply]
      rw [pl.inside _ hi _ hz, Split.onChart_out j p hn]
    · exact pl.outside _ hc

theorem chart_support (hj : Chart j 0 1 a b) (p : Split.orderPerm) :
    Supported (Set.Ioo a b) (Split.onChart j p) := by
  rw [← hj.left, ← hj.right]
  intro t ht
  by_cases h : t ∈ Set.Icc (j 0) (j 1)
  · rcases h.1.eq_or_lt with e | e
    · rw [← e, Split.onChart_lo]
    rcases h.2.eq_or_lt with e' | e'
    · rw [e', Split.onChart_hi]
    · exact (ht ⟨e,e'⟩).elim
  · exact Split.onChart_out _ _ h

/-- The chart only needs to be PL on the unit interval. -/
theorem chart_global (hj : Chart j 0 1 a b) {p : Split.orderPerm} (hp : p.val ∈ Rotations.F) :
    Global (Split.onChart j p) := by
  have hu : Chart (Split.toLine p) 0 1 0 1 := by
    refine ⟨toLine_global hp _ _, ?_, ?_⟩
    · exact Split.onChart_lo 1 p
    · exact Split.onChart_hi 1 p
  have h : Chart (Split.onChart j p) a b a b := (hj.comp hu).comp hj.symm
  have ha : a ∈ Charts.dyad := by
    rw [← hj.left]
    exact (hj.pl.preserves ⟨le_rfl,zero_le_one⟩).mpr Charts.dyad.zero_mem
  have hb : b ∈ Charts.dyad := by
    rw [← hj.right]
    exact (hj.pl.preserves ⟨zero_le_one,le_rfl⟩).mpr Charts.dyad.one_mem
  have hab : a ≤ b := by
    rw [← hj.left, ← hj.right]
    exact j.monotone zero_le_one
  exact h.pl.extend_fixed hab ha hb
    (fun t ht => chart_support hj p _ (fun hm => (not_lt_of_ge ht) hm.1))
    (fun t ht => chart_support hj p _ (fun hm => (not_lt_of_ge ht) hm.2))

theorem action_word (A : Alphabet) (hw : WindowRule ternary n C)
    (hj : Chart j 0 1 a b) (sep : Separated C (Set.Icc a b))
    {p : Split.orderPerm} (hp : p.val ∈ Rotations.F) :
    ∃ w : Word A.d, Fixed A w ∧ ∀ s, Agrees A s →
      OnBox (eval s w).toEquiv (coordinate C j) (parallel (fun _ => p.val)) := by
  have hs : Supported (Set.Icc a b) (Split.onChart j p) :=
    fun x hx => chart_support hj p x (fun h => hx ⟨h.1.le, h.2.le⟩)
  obtain ⟨w, fixed, hw⟩ := of_realized A
    (LongWindow.on_closed ternary_quasiPeriodic A.generators hw sep (chart_global hj hp) hs)
  refine ⟨w, fixed, fun s hs => placed_box (hw s hs) ?_⟩
  rw [hj.left, hj.right]

theorem shift_word (A : Alphabet) (hw : WindowRule ternary n C)
    (hj : Chart j 0 1 a b) (sep : Separated C (Set.Icc a b)) :
    ∃ w : Word A.d, Fixed A w ∧ ∀ s, Agrees A s →
      OnBox (eval s w).toEquiv (coordinate C j) (parallel (fun _ => S)) :=
  action_word A hw hj sep (p := ⟨S, Static.increasing Rotations.shift_mem⟩) Rotations.shift_mem

theorem shift_in (A : Alphabet) (hw : WindowRule ternary n C)
    (hj : Chart j 0 1 a b) (la : l < a) (br : b < r) (sep : Separated C (Set.Ioo l r)) :
    ∃ w : Word A.d, Fixed A w ∧ ∀ s, Agrees A s →
      OnBox (eval s w).toEquiv (coordinate C j) (parallel (fun _ => S)) := by
  have hi : Set.Icc a b ⊆ Set.Ioo l r :=
    fun _ ht => ⟨lt_of_lt_of_le la ht.1, lt_of_le_of_lt ht.2 br⟩
  exact shift_word A hw hj (fun p hp q hq t ht u hu => sep p hp q hq t (hi ht) u (hi hu))

/-- The same word sends both binary names of each dyadic endpoint to
the correct point of the target chart, at every selected occurrence. -/
theorem move_word (A : Alphabet) (hw : WindowRule ternary n C)
    (hj : Chart j 0 1 a b) (hk : Chart k 0 1 c d)
    (la : l < a) (br : b < r) (lc : l < c) (dr : d < r)
    (sep : Separated C (Set.Ioo l r)) :
    ∃ w : Word A.d, Fixed A w ∧ ∀ s, Agrees A s →
      ∀ y : C × X, eval s w (coordinate C j y) = coordinate C k y := by
  obtain ⟨f, hf, sf, he, _⟩ := hj.transport hk la br lc dr
  obtain ⟨w, fixed, pl⟩ := interval A hw sep hf sf
  refine ⟨w, fixed, ?_⟩
  rintro s hs ⟨i,x⟩
  have hx := Split.value_bounds x
  have h := hj.maps (show Split.value x ∈ Set.Icc (0 : ℝ) 1 from hx)
  have hi : j (Split.value x) ∈ Set.Ioo l r :=
    ⟨lt_of_lt_of_le la h.1, lt_of_le_of_lt h.2 br⟩
  change eval s w (Localized.chart i.val (j (Split.value x))) =
    Localized.chart i.val (k (Split.value x))
  rw [(pl s hs).inside i.val i.property _ hi, he _ hx]

#print axioms of_closure
#print axioms interval_all_stages
#print axioms placed_box
#print axioms action_word
#print axioms shift_word
#print axioms move_word

end
end K2179.Words
