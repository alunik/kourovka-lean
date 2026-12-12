import K2179.Entries
import K2179.Transmission
import K2179.CutEntry
import K2179.Assemble

/-! Actual power factors in the three binary output charts of each parent
type. Colouring determines the charts before any exponent is chosen. -/
namespace K2179.Stages
open K2179.Spacing K2179.Units K2179.Letters K2179.Recurrence
open K2179.Insert (Pair Valid X OnBox perm parallel)
open K2179.Localized (chart)
open K2179.Words (coordinate)
noncomputable section
open Classical
variable {A : Alphabet} {G : Grid} {g : K2179.Word A.d} {p : A.Prepared G g}
  {L : Selection p.P (p.D : ℝ)} {k : ℕ} {z : ℝ} {T : L.Types k z} {N : ℕ} {J : Line}

namespace Output
variable {P : ℤ → Prop} {D : ℝ} {M : Selection P D} (U : M.Types k z)

def Y (c : U.Color) : Option Bool → Line
  | none => M.localChart (U.rep c)
  | some b => U.cutChart c b

theorem inside (hd : D ∈ Charts.dyad) (c : U.Color) (t : Option Bool) :
    Access.Inside (-4*D) (U.width c + 4*D) (Y U c t) := by
  have w := U.width_pos c
  have a := M.pos
  cases t with
  | none =>
    apply Access.Inside.of_chart (M.local_spec (U.rep c))
    · linarith
    · change U.width c < _
      linarith
  | some b =>
    apply Access.Inside.of_chart (U.cutChart_spec hd c b) <;> split <;> linarith

def loc (c : U.Color) (t : Option Bool) (j : M.ParentId) (x : X) : ℝ :=
  chart (M.anchor j) (Y U c t (Split.value x))

theorem image (hd : D ∈ Charts.dyad) {c : U.Color} {j : M.ParentId}
    (h : U.color j = c) (t : Option Bool) :
    Set.range (loc U c t j) = (M.span j t).carrier := by
  have eq (v : Line) {a b : ℝ} (hv : DyadicPL.Chart v 0 1 a b)
      (R : Barriers.Tile) (he : ∀ x, chart (M.anchor j) x ∈ R.carrier ↔ x ∈ Set.Icc a b) :
      Set.range (fun x => chart (M.anchor j) (v (Split.value x))) = R.carrier := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact (he _).mpr (hv.maps (Split.value_bounds x))
    · obtain ⟨x,rfl⟩ := M.chart_onto j y
      intro hx
      have hm := (he x).mp hx
      rw [← hv.image] at hm
      obtain ⟨r,hr,rfl⟩ := hm
      obtain ⟨u,rfl⟩ := Split.value_onto hr
      exact ⟨u,rfl⟩
  cases t with
  | none =>
    refine eq _ (M.local_spec (U.rep c)) (M.region j) ?_
    intro x
    rw [M.chart_interval, U.radius_eq ((U.color_rep c).trans h.symm)]
  | some b =>
    refine eq _ (U.cutChart_spec hd c b) (M.boundary (M.face j b)) ?_
    intro x
    rw [M.boundary_interval,U.width_eq h]

end Output
open Output

def Models (p : A.Prepared G g) {L : Selection p.P (p.D : ℝ)} (T : L.Types k z)
    (N : ℕ) (J : Line) (c : T.Color) (t : Option Bool) (F : Supply → Pair → Pair) : Prop :=
  ∀ j, T.color j = c → ∀ s : L.Index → Parameter, ∀ u : Supply, s (j,true) = u.val →
    ∀ x, L.task J (residual p L N J s) j t (loc T c t j x) =
      loc T c t j (F u (s (j,false)).val false x)

theorem tile_models (d : Transmission.Delivery p L T N J) (b : Supply) (c : T.Color) :
    ∃ E : Entry b, Models p T N J c none E.H := by
  obtain ⟨E,he⟩ := tile_entry d.spec (T.rep c) b
  refine ⟨E,?_⟩
  intro j hj s u hu x
  let i := T.rep c
  let f := s (j,false)
  let r := sample (p := p) i u f
  have h : ∀ a, r (i,a) = s (j,a) := by
    rintro (_ | _)
    · simp [r,sample,f]
    · simp [r,sample,hu]
  have hm := (L.local_spec i).maps (Split.value_bounds x)
  obtain ⟨y,ha,hb⟩ := d.propagate i j ((T.color_rep c).trans hj.symm) r s h _ hm.1 hm.2
  have H : chart (L.anchor i) (L.localChart i (Split.value (E.H u f.val false x))) =
      chart (L.anchor i) y := (he u f x).trans ha
  exact hb.trans (congrArg (chart (L.anchor j)) ((L.chart_inj i H).symm))

theorem cut_models (d : Transmission.Delivery p L T N J) (b : Supply) (c : T.Color) (a : Bool) :
    ∃ E : Entry b, Models p T N J c (some a) E.H := by
  obtain ⟨q,hq,w,hw⟩ := d.spec.cut_entry c a
  refine ⟨⟨fun _ _ => q.val.val,fun _ => w,fun _ => [],fun _ _ _ => q.val.property,
    fun _ f hf => hw ⟨f,hf⟩,Buffer.constant b (fun _ _ _ => rfl)⟩,?_⟩
  intro j hj s u hu x
  have h := hq j hj x
  by_cases o : L.owns j a
  · rw [Selection.task,ite_eq_left o]
    rw [ite_eq_left o] at h
    exact h
  · rw [Selection.task,ite_eq_right o]
    rw [ite_eq_right o] at h
    exact h

theorem target_models (d : Transmission.Delivery p L T N J) :
    ∃ F : T.Color → Targets (Option Bool) Supply,
      ∀ c t, Models p T N J c t ((F c).H t) := by
  let b := baseline (p.q 0) (p.finite 0)
  have h : ∀ c t, ∃ E : Entry b, Models p T N J c t E.H := by
    rintro c (_|a)
    · exact tile_models d b c
    · exact cut_models d b c a
  choose E model using h
  exact ⟨fun c => entries (E c), model⟩

#print axioms Output.image
#print axioms tile_models
#print axioms cut_models
#print axioms target_models
end
end K2179.Stages
