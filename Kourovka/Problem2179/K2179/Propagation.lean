import K2179.Types

/-!
# Propagation of all powers across a finite parent type

A starting point on the parent, even with an extra four displacement
bounds on either side, can only encounter a child of this parent.
The candidate child can be selected in parent coordinates. Updating just
this one parameter therefore suffices to compare all of the powers on
two equal types under arbitrary assignments agreeing at the two children.
-/

namespace K2179.Spacing

open K2179.Recurrence K2179.Selectors K2179.Stages K2179.Units
open K2179.Localized (Site chart)
open K2179.Barriers (Near)

noncomputable section
variable {P : ℤ → Prop} {D z : ℝ} {k : ℕ}
variable {A : Alphabet} {G : Grid} {g : K2179.Word A.d}

namespace Selection

variable (L : Selection P D)

/-- Coordinate of the selected child midpoint in the parent chart. -/
def childAt (i : L.ParentId) (b : Bool) : ℝ :=
  ((L.radius i : ℝ) + L.offset (i,b)) / 2

theorem childAt_bounds (i : L.ParentId) (b : Bool) :
    0 ≤ L.childAt i b ∧ L.childAt i b ≤ L.radius i := by
  have hh : (L.offset (i,b)).natAbs ≤ (L.radius i).natAbs := L.offset_bound _
  have hr := L.radius_pos i
  have lo : -(L.radius i : ℝ) ≤ L.offset (i,b) := by
    exact_mod_cast (show -L.radius i ≤ L.offset (i,b) by omega)
  have hi : (L.offset (i,b) : ℝ) ≤ L.radius i := by
    exact_mod_cast (show L.offset (i,b) ≤ L.radius i by omega)
  unfold childAt
  constructor <;> linarith

theorem chart_from_child (i : L.ParentId) (b : Bool) (x : ℝ) :
    chart (L.anchor i) x = frame (L.centre (i,b)) (x - L.childAt i b) := by
  have h := L.chart_centre i b (x - L.childAt i b)
  rw [show ((L.radius i : ℝ) + L.offset (i,b)) / 2 = L.childAt i b from rfl,
    add_sub_cancel] at h
  exact h

theorem near_frame (i : L.Index) (t : ℝ) :
    Near (L.tile i) D (frame (L.centre i) t) ↔ |t| ≤ (L.width i : ℝ) / 2 + D := by
  rw [Barriers.near_iff L.pos.le, Set.mem_Icc, abs_le]
  simp only [tile,lo,hi,coord,Int.cast_sub,Int.cast_add,frame]
  split <;> constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem near_chart (i : L.ParentId) (b : Bool) (x : ℝ) :
    Near (L.tile (i,b)) D (chart (L.anchor i) x) ↔
      |x - L.childAt i b| ≤ (L.width (i,b) : ℝ) / 2 + D := by
  rw [L.chart_from_child i b, L.near_frame]

theorem chart_stretch {i : L.ParentId} {x : ℝ} (hl : -(4 * D) ≤ x)
    (hr : x ≤ (L.radius i : ℝ) + 4 * D) :
    coord (L.start i) - 4 * D ≤ chart (L.anchor i) x ∧
      chart (L.anchor i) x ≤ coord (L.stop i) + 4 * D := by
  rw [L.chart_anchor,frame]
  simp only [coord,start,stop,Int.cast_sub,Int.cast_add]
  split <;> constructor <;> linarith

theorem near_parent {i : L.ParentId} {x : ℝ} (hl : -(4 * D) ≤ x)
    (hr : x ≤ (L.radius i : ℝ) + 4 * D) {a : L.Index}
    (ha : Near (L.tile a) D (chart (L.anchor i) x)) : a.1 = i := by
  obtain ⟨h₁,h₂⟩ := L.chart_stretch hl hr
  obtain ⟨l,r⟩ := Barriers.near_iff L.pos.le |>.mp ha
  change coord (L.lo a) - D ≤ _ at l
  change _ ≤ coord (L.hi a) + D at r
  obtain ⟨u,v⟩ := L.margins a
  rcases next_cases (L.next a.1) (L.next i) with h | h | h
  · linarith [L.gap v,coord_mono h,L.pos]
  · linarith [L.gap u,coord_mono h,L.pos]
  · apply Subtype.ext
    unfold start stop at h
    omega

namespace Types
variable {L} (T : L.Types k z)

theorem childAt_eq {i j : L.ParentId} (h : T.color i = T.color j) (b : Bool) :
    L.childAt i b = L.childAt j b := by
  rw [childAt,childAt,T.radius_eq h,T.offset_eq h b]

theorem near_iff {i j : L.ParentId} (h : T.color i = T.color j) (b : Bool) (x : ℝ) :
    Near (L.tile (i,b)) D (chart (L.anchor i) x) ↔
      Near (L.tile (j,b)) D (chart (L.anchor j) x) := by
  rw [L.near_chart,L.near_chart,T.childAt_eq h b,T.child_width_eq h b]

/-- Choose a common child before reading either assignment. If neither
child is reached, the first one is an equally valid choice. -/
theorem candidate {i j : L.ParentId} (h : T.color i = T.color j) {x : ℝ}
    (hl : -(4 * D) ≤ x) (hr : x ≤ (L.radius i : ℝ) + 4 * D) :
    ∃ b : Bool, (∀ a : L.Index, Near (L.tile a) D (chart (L.anchor i) x) → a = (i,b)) ∧
      ∀ a : L.Index, Near (L.tile a) D (chart (L.anchor j) x) → a = (j,b) := by
  have hj : x ≤ (L.radius j : ℝ) + 4 * D := by rwa [← T.radius_eq h]
  by_cases ho : Near (L.tile (i,true)) D (chart (L.anchor i) x)
  · exact ⟨true, fun _ ha => L.spaced.unique ha ho,
      fun _ ha => L.spaced.unique ha ((T.near_iff h true x).mp ho)⟩
  refine ⟨false,?_,?_⟩
  · rintro ⟨m,b⟩ ha
    have e : m = i := L.near_parent hl hr ha
    subst m
    cases b
    · rfl
    · exact (ho ha).elim
  · rintro ⟨m,b⟩ ha
    have e : m = j := L.near_parent hl hj ha
    subst m
    cases b
    · rfl
    · exact (ho ((T.near_iff h true x).mpr ha)).elim

end Types


def single (q : Values) (i : L.Index) (a : Parameter) : L.Index → Parameter :=
  Function.update (L.read q) i a

theorem single_write (q : Values) (i : L.Index) (a : Parameter) :
    L.write q (L.single q i a) = Function.update q (L.centre i) a := by
  funext m
  by_cases h : ∃ j, L.centre j = m
  · obtain ⟨j,rfl⟩ := h
    rw [L.write_on]
    by_cases e : j = i
    · subst j
      simp [single]
    · have ne : L.centre j ≠ L.centre i := fun h => e (L.centre_injective h)
      simp [single,e,ne,read]
  · have ne : m ≠ L.centre i := fun e => h ⟨i,e.symm⟩
    rw [L.write_off q _ _ h, Function.update_of_ne ne]

end Selection

variable (p : A.Prepared G g) (L : Selection p.P (p.D : ℝ))

theorem single_power (s : L.Index → Parameter) (i : L.Index) {x : ℝ}
    (hc : ∀ a : L.Index, Near (L.tile a) p.D x → a = i) (n : ℤ) :
    (Barriers.eval (L.letters A G p.q s) g ^ n) x =
      (K2179.eval (A.tuple G (Function.update p.q (L.centre i) (s i))) g ^ n) x := by
  have h := (prepared p L).insulate (s := s) (t := L.single p.q i (s i)) (x := x)
    (fun a ha => by rw [hc a ha]; simp [Selection.single])
  have e := h.power n
  unfold Selection.letters at e
  rw [L.single_write, A.signed_value G (Function.update p.q (L.centre i) (s i)) g] at e
  exact e

theorem displacement (s : L.Index → Parameter) (x : ℝ) (n : ℤ) :
    |(Barriers.eval (L.letters A G p.q s) g ^ n) x - x| ≤ p.D := by
  simpa only [Barriers.state,Barriers.eval_nil] using
    ((prepared p L).bound s x n g [] (List.append_nil _)).le

theorem chart_dist (a : Site) (x y : ℝ) :
    |chart a y - chart a x| = |y - x| := by
  unfold chart
  split
  · rw [add_sub_add_left_eq_sub]
  · rw [add_sub_add_left_eq_sub,neg_sub_neg,abs_sub_comm]



theorem propagation_extended :
    ∃ k : ℕ, ∀ k' : ℕ, k ≤ k' → ∀ (z : ℝ) (T : L.Types k' z) (i j : L.ParentId),
      T.color i = T.color j → ∀ s s' : L.Index → Parameter,
      (∀ b : Bool, s (i,b) = s' (j,b)) → ∀ (n : ℤ) (x : ℝ),
      -(4 * (p.D : ℝ)) ≤ x → x ≤ (L.radius i : ℝ) + 4 * p.D →
      ∃ y : ℝ, (Barriers.eval (L.letters A G p.q s) g ^ n) (chart (L.anchor i) x) =
          chart (L.anchor i) y ∧
        (Barriers.eval (L.letters A G p.q s') g ^ n) (chart (L.anchor j) x) =
          chart (L.anchor j) y ∧ |y - x| ≤ p.D := by
  obtain ⟨m,hm⟩ := L.cuts.frequent.radius_bound
  have good : Good G := ⟨p.P,p.r,p.R,p.tiling⟩
  obtain ⟨r,hr⟩ := A.update_powers good p.regular g ((m : ℝ) + 5 * p.D)
  refine ⟨r,?_⟩
  intro k' hk' z T i j h s s' e n x hx hx'
  obtain ⟨b,bi,bj⟩ := T.candidate h hx hx'
  let t := x - L.childAt i b
  have fi : chart (L.anchor i) x = frame (L.centre (i,b)) t := L.chart_from_child i b x
  have fj : chart (L.anchor j) x = frame (L.centre (j,b)) t := by
    rw [L.chart_from_child j b, ← T.childAt_eq h b]
  have ht : |t| ≤ (m : ℝ) + 4 * p.D := by
    have h₀ := hm _ _ (L.parent i).2
    have hm' : (L.radius i : ℝ) ≤ m := by exact_mod_cast (show L.radius i ≤ (m : ℤ) by omega)
    obtain ⟨hl,hu⟩ := L.childAt_bounds i b
    unfold t
    rw [abs_le]
    constructor <;> linarith
  let a := s (i,b)
  let v := fun c : ℤ => K2179.eval (A.tuple G (Function.update p.q c a)) g
  have ei (l : ℤ) : (Barriers.eval (L.letters A G p.q s) g ^ l) (chart (L.anchor i) x) =
      (v (L.centre (i,b)) ^ l) (frame (L.centre (i,b)) t) := by
    rw [single_power p L s (i,b) bi l, fi]
  have ej : (Barriers.eval (L.letters A G p.q s') g ^ n) (chart (L.anchor j) x) =
      (v (L.centre (j,b)) ^ n) (frame (L.centre (j,b)) t) := by
    rw [single_power p L s' (j,b) bj n, ← e b, fj]
  have inside (l : ℤ) :
      |(v (L.centre (i,b)) ^ l) (frame (L.centre (i,b)) t) -
        (L.centre (i,b) : ℝ) / 2| ≤ (m : ℝ) + 5 * p.D := by
    rw [← ei]
    apply (abs_sub_le _ (chart (L.anchor i) x) _).trans
    have hdist : |chart (L.anchor i) x - (L.centre (i,b) : ℝ) / 2| = |t| := by
      rw [← abs_unframe,fi,unframe_frame]
    linarith [displacement p L s (chart (L.anchor i) x) l]
  let u := unframe (L.centre (i,b)) ((v (L.centre (i,b)) ^ n) (frame (L.centre (i,b)) t))
  have hu : (v (L.centre (j,b)) ^ n) (frame (L.centre (j,b)) t) =
      frame (L.centre (j,b)) u :=
    hr a _ _ (word_shrink (T.centre_word h b) hk') t inside n
  let y := L.childAt i b + u
  have yi : chart (L.anchor i) y =
      (v (L.centre (i,b)) ^ n) (frame (L.centre (i,b)) t) := by
    rw [L.chart_from_child i b, show y - L.childAt i b = u by unfold y; ring]
    exact frame_unframe _ _
  have yj : chart (L.anchor j) y = frame (L.centre (j,b)) u := by
    rw [L.chart_from_child j b, ← T.childAt_eq h b, show y - L.childAt i b = u by unfold y; ring]
  refine ⟨y,(ei n).trans yi.symm,ej.trans (hu.trans yj.symm),?_⟩
  rw [← chart_dist (L.anchor i), yi, ← ei n]
  exact displacement p L s _ _


theorem propagation :
    ∃ k : ℕ, ∀ k' : ℕ, k ≤ k' → ∀ (z : ℝ) (T : L.Types k' z) (i j : L.ParentId),
      T.color i = T.color j → ∀ s s' : L.Index → Parameter,
      (∀ b : Bool, s (i,b) = s' (j,b)) → ∀ (n : ℕ) (x : ℝ),
      0 ≤ x → x ≤ (L.radius i : ℝ) →
      ∃ y : ℝ, (Barriers.eval (L.letters A G p.q s) g ^ n) (chart (L.anchor i) x) =
          chart (L.anchor i) y ∧
        (Barriers.eval (L.letters A G p.q s') g ^ n) (chart (L.anchor j) x) =
          chart (L.anchor j) y ∧ |y - x| ≤ p.D := by
  obtain ⟨k,hk⟩ := propagation_extended p L
  refine ⟨k,?_⟩
  intro k' hk' z T i j h s s' e n x hx hx'
  simpa only [zpow_natCast] using hk k' hk' z T i j h s s' e n x
    (by linarith [p.radius_pos]) (by linarith [p.radius_pos])

#print axioms Selection.Types.candidate
#print axioms single_power
#print axioms propagation_extended
#print axioms propagation

end
end K2179.Spacing
