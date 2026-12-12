import K2179.Letters
import K2179.Postcompose

/-!
# Changing the controller in a region independent of the parameter

The assumption is pointwise and only concerns valid parameters. The
correction H(1) F(1)⁻¹ agrees with the identity on every request chart.
This allows reattachment to the original family, including its formal
values on arbitrary, possibly invalid oracle pairs.
-/

namespace K2179.Controller

open K2179.Sep K2179.Bridge

/-- Each forward evaluation either agrees, or was and remains independent
of the parameter. There is no restriction on H at invalid pairs. -/
def Change (F H : Insert.Pair → Insert.Pair) : Prop :=
  ∀ x, (∀ q, Insert.Valid q → H q false x = F q false x) ∨
    ((∀ q, Insert.Valid q → F q false x = F Insert.blank false x) ∧
     (∀ q, Insert.Valid q → H q false x = H Insert.blank false x))

def correction (F H : Insert.Pair → Insert.Pair) : Insert.Pair :=
  Insert.compose (H Insert.blank) (Insert.flip true (F Insert.blank))

def corrected (F H : Insert.Pair → Insert.Pair) (q : Insert.Pair) : Insert.Pair :=
  Insert.compose (correction F H) (F q)

variable {F H : Insert.Pair → Insert.Pair}

theorem correction_valid (hf : Admissible F) (hh : Insert.Valid (H Insert.blank)) :
    Insert.Valid (correction F H) :=
  hh.compose ((hf.family.valid _ Insert.blank_valid).flip true)

theorem correction_blank (hf : Admissible F) (H : Insert.Pair → Insert.Pair) (x : Bits) :
    correction F H false (F Insert.blank false x) = H Insert.blank false x :=
  congrArg (H Insert.blank false) ((hf.family.valid _ Insert.blank_valid).undo false x)

/-- If the inverse image of y is parameter-dependent, the blank correction
must fix y. This argument uses only the two valid parameters q and blank. -/
theorem fixed_at_change (hf : Admissible F) (hc : Change F H)
    {q : Insert.Pair} (hq : Insert.Valid q) {y : Bits}
    (hm : F q true y ≠ F Insert.blank true y) : correction F H false y = y := by
  let x := F Insert.blank true y
  have old : F Insert.blank false x = y := (hf.family.valid _ Insert.blank_valid).undo true y
  rcases hc x with h | ⟨h, _⟩
  · exact (h Insert.blank Insert.blank_valid).trans old
  · have e : F q false x = y := (h q hq).trans old
    apply (hm ?_).elim
    rw [← e]
    have undo : F q true (F q false x) = x := (hf.family.valid _ hq).undo false x
    rw [undo]
    exact congrArg (F Insert.blank true) e.symm

theorem forward_eq (hf : Admissible F) (hc : Change F H)
    (q : Insert.Pair) (hq : Insert.Valid q) (x : Bits) :
    corrected F H q false x = H q false x := by
  change correction F H false (F q false x) = H q false x
  by_cases he : F q false x = F Insert.blank false x
  · rw [he, correction_blank hf]
    rcases hc x with h | ⟨_, h⟩
    · rw [h _ Insert.blank_valid, h _ hq, he]
    · exact (h q hq).symm
  · have hm : F q true (F q false x) ≠ F Insert.blank true (F q false x) := by
      intro e
      have undo : F q true (F q false x) = x := (hf.family.valid _ hq).undo false x
      have cancel : F Insert.blank false (F Insert.blank true (F q false x)) = F q false x :=
        (hf.family.valid _ Insert.blank_valid).undo true _
      rw [← e, undo] at cancel
      exact he cancel.symm
    rw [fixed_at_change hf hc hq hm]
    rcases hc x with h | ⟨h, _⟩
    · exact (h q hq).symm
    · exact (he (h q hq)).elim

theorem pair_ext {f g : Insert.Pair} (hf : Insert.Valid f) (hg : Insert.Valid g)
    (h : ∀ x, f false x = g false x) : f = g := by
  funext b x
  cases b with
  | false => exact h x
  | true =>
    have e : f false (g true x) = x := (h _).trans (hg.undo true x)
    exact (congrArg (f true) e.symm).trans (hf.undo false _)

theorem corrected_eq (hf : Admissible F) (hv : ∀ q, Insert.Valid q → Insert.Valid (H q))
    (hc : Change F H) (q : Insert.Pair) (hq : Insert.Valid q) : corrected F H q = H q :=
  pair_ext ((correction_valid hf (hv _ Insert.blank_valid)).compose (hf.family.valid q hq))
    (hv q hq) (forward_eq hf hc q hq)

/-- In every neighborhood of every tail there is a point moved by a valid
oracle of either specified sign. -/
theorem movable (c : Bool) (x : Bits) (n : ℕ) :
    ∃ y, Insert.Agree n x y ∧ ∃ q : Insert.Pair, Insert.Valid q ∧ q c y ≠ y := by
  obtain ⟨p, z, hp, rfl⟩ := split_at x n
  obtain ⟨t, ht⟩ := Postcompose.shift_test c
  refine ⟨front p t, ?_, Letters.into p Insert.binaryShift,
    Letters.into_valid _ Insert.binaryShift_valid, ?_⟩
  · intro i hi
    exact front_before _ _ _ (by rwa [hp])
  · rw [Letters.into_in]
    exact fun e => ht (congrFun (front_inj p e.symm) 0)

/-- A valid map fixing every movable tail of a cylinder fixes its endpoints
and all its remaining tails by continuity. -/
theorem fixed_by_density {g : Insert.Pair} (hg : Insert.Valid g) (u : Word) (c : Bool)
    (h : ∀ x q, Insert.Valid q → q c x ≠ x → g false (front u x) = front u x) :
    ∀ x, g false (front u x) = front u x := by
  intro x
  funext n
  obtain ⟨m, hm⟩ := hg.cont false (front u x) (n+1)
  obtain ⟨y, hy, q, hq, hmoves⟩ := movable c x (max m (n+1))
  have agree : Insert.Agree (max m (n+1)) (front u x) (front u y) := by
    rw [front_eq, front_eq]
    exact (hy.put_left u).weaken (Nat.le_add_right _ _)
  have he := hm (front u y) (agree.weaken (le_max_left _ _)) n (Nat.lt_succ_self _)
  rw [h y q hq hmoves] at he
  exact he.trans (agree n (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))).symm

theorem fixes_inverse_chart (hf : Admissible F) (hh : Insert.Valid (H Insert.blank))
    (hc : Change F H) {c : Bool} {u v : Word}
    (h : Transfer.Call (view F true) c u v) :
    ∀ x, correction F H false (front u x) = front u x := by
  apply fixed_by_density (correction_valid hf hh) u c
  intro x q hq hm
  apply fixed_at_change hf hc hq
  intro eq
  apply hm
  exact front_inj v ((h q x).symm.trans (eq.trans (h Insert.blank x)))

theorem fixes_forward_chart (hf : Admissible F) (hh : Insert.Valid (H Insert.blank))
    (hc : Change F H) {c : Bool} {u v : Word}
    (h : Transfer.Call (view F false) c u v) :
    ∀ x, correction F H false (front v x) = front v x := by
  apply fixed_by_density (correction_valid hf hh) v c
  intro x q hq hm
  have old : F Insert.blank false (front u x) = front v x := h Insert.blank x
  rcases hc (front u x) with hh | ⟨constant, _⟩
  · rw [← old, correction_blank hf, hh _ Insert.blank_valid]
  · exact (hm (front_inj v ((h q x).symm.trans ((constant _ hq).trans old)))).elim

/-- The corrected family has the same value at every valid pair, and its
formal extension is admissible. Only the forward direction of the new
blank template needs finite residuals and dense patches. -/
theorem admissible (hf : Admissible F) (hh : Insert.Valid (H Insert.blank))
    (fs : FiniteState (H Insert.blank false)) (dp : DensePatches (H Insert.blank false))
    (hc : Change F H) : Admissible (corrected F H) := by
  have h := correction_valid hf hh
  let T : Bits ≃ₜ Bits :=
    ⟨Insert.perm h, Letters.continuous_valid h false, Letters.continuous_valid h true⟩
  have ht : Postcompose.pair T = correction F H := by
    funext b x
    cases b <;> rfl
  have ft : FiniteState T := fs.comp (hf.rational true).1
  have dt : DensePatches T :=
    dp.comp ((Postcompose.dense_iff _ true).mpr (hf.family.patches true))
  have hs : ∀ c u, u ∈ Transfer.calls (view F true) c → Patch T u := by
    rintro c u ⟨v, hv⟩
    exact ⟨u, fixes_inverse_chart hf hh hc hv⟩
  have result := Postcompose.admissible hf T (h.inc false) ft dt hs
  rwa [ht] at result

theorem replace (hf : Admissible F) (hv : ∀ q, Insert.Valid q → Insert.Valid (H q))
    (fs : FiniteState (H Insert.blank false)) (dp : DensePatches (H Insert.blank false))
    (hc : Change F H) :
    ∃ G : Insert.Pair → Insert.Pair, Admissible G ∧ ∀ q, Insert.Valid q → G q = H q :=
  ⟨corrected F H, admissible hf (hv _ Insert.blank_valid) fs dp hc, corrected_eq hf hv hc⟩

/-- Exact preservation of the original formal calls on arbitrary oracle pairs. -/
theorem retain_call (hf : Admissible F) (hh : Insert.Valid (H Insert.blank)) (hc : Change F H)
    {b c : Bool} {u v : Word} (h : Transfer.Call (view F b) c u v) :
    Transfer.Call (view (corrected F H) b) c u v := by
  intro q x
  cases b with
  | false =>
    exact (congrArg (correction F H false) (h q x)).trans
      (fixes_forward_chart hf hh hc h (q c x))
  | true =>
    have he := fixes_inverse_chart hf hh hc h x
    have undo : correction F H true (front u x) = front u x :=
      (congrArg (correction F H true) he.symm).trans ((correction_valid hf hh).undo false _)
    exact (congrArg (F q true) undo).trans (h q x)

/-- At an original input with no request, the corrected value is constant
over all oracles. An inverse evaluation could enter an old request only at
a point fixed by the correction. -/
theorem constant_off (hf : Admissible F) (hh : Insert.Valid (H Insert.blank)) (hc : Change F H)
    {b : Bool} {x : Bits} (hx : ¬ Transfer.Hit (view F b) x) (q : Insert.Pair) :
    corrected F H q b x = corrected F H Insert.blank b x := by
  cases b with
  | false => exact congrArg (correction F H false) ((hf.rational false).locality x hx q)
  | true =>
    have hn : ¬ Transfer.Hit (view F true) (correction F H true x) := by
      rintro ⟨c, u, v, z, hu, he⟩
      have undo : correction F H false (correction F H true x) = x :=
        (correction_valid hf hh).undo true _
      rw [he, fixes_inverse_chart hf hh hc hu] at undo
      exact hx ⟨c, u, v, z, hu, undo.symm⟩
    exact (hf.rational true).locality _ hn q

/-- There are no new formal calls, including at the two endpoints of a chart. -/
theorem call_iff (hf : Admissible F) (hh : Insert.Valid (H Insert.blank)) (hc : Change F H)
    {b c : Bool} {u v : Word} :
    Transfer.Call (view (corrected F H) b) c u v ↔ Transfer.Call (view F b) c u v := by
  refine ⟨?_, retain_call hf hh hc⟩
  intro h q x
  have hit : Transfer.Hit (view F b) (front u x) := by
    by_contra hn
    let a : Insert.Pair := fun _ _ _ => false
    let z : Insert.Pair := fun _ _ _ => true
    have e := (constant_off hf hh hc hn a).trans (constant_off hf hh hc hn z).symm
    have bad : a c x = z c x := front_inj v ((h a x).symm.trans (e.trans (h z x)))
    exact Bool.false_ne_true (congrFun bad 0)
  obtain ⟨e, i, j, y, hij, hy⟩ := hit
  refine Eq.trans ?_ (h q x)
  rw [hy]
  exact (hij q y).trans (retain_call hf hh hc hij q y).symm

theorem replace_preserving_calls (hf : Admissible F)
    (hv : ∀ q, Insert.Valid q → Insert.Valid (H q))
    (fs : FiniteState (H Insert.blank false)) (dp : DensePatches (H Insert.blank false))
    (hc : Change F H) :
    ∃ G : Insert.Pair → Insert.Pair, Admissible G ∧
      (∀ q, Insert.Valid q → G q = H q) ∧
      (∀ b c u v, Transfer.Call (view G b) c u v ↔ Transfer.Call (view F b) c u v) :=
  ⟨corrected F H, admissible hf (hv _ Insert.blank_valid) fs dp hc, corrected_eq hf hv hc,
    fun _ _ _ _ => call_iff hf (hv _ Insert.blank_valid) hc⟩

#print axioms K2179.Controller.replace
#print axioms K2179.Controller.replace_preserving_calls

end K2179.Controller
