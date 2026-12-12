import K2179.Unsplit

/-!
# The binary order group as a group of real line maps

Every order-preserving binary permutation descends. Its real unit action
preserves the dyadics and can be extended by the identity outside the unit
interval. Conjugating this action puts it on any prescribed dyadic interval.
-/

namespace K2179.Split

open K2179.Insert K2179.Charts

noncomputable section

def orderPerm : Subgroup (Equiv.Perm X) where
  carrier := {p | ∀ x y, Earlier x y → Earlier (p x) (p y)}
  one_mem' := fun _ _ h => h
  mul_mem' := fun hp hq x y h => hp _ _ (hq x y h)
  inv_mem' := by
    intro p hp x y h
    have hn : p.symm x ≠ p.symm y := by
      intro e
      have e' := p.symm.injective e
      exact (earlier_of_ne_aux h e')
    rcases earlier_total hn with k | k
    · exact k
    · have hk := hp _ _ k
      rw [p.apply_symm_apply, p.apply_symm_apply] at hk
      exact (earlier_asymm h hk).elim
where
  earlier_of_ne_aux {x y : X} (h : Earlier x y) (he : x = y) : False := by
    subst y
    exact earlier_asymm h h

def fromPerm (p : orderPerm) : Pair
  | false => p.val
  | true => p.val.symm

theorem fromPerm_valid (p : orderPerm) : Valid (fromPerm p) := by
  apply valid_of_order
  · rintro (_ | _) x
    · exact p.val.symm_apply_apply x
    · exact p.val.apply_symm_apply x
  · rintro (_ | _)
    · exact p.property
    · exact (p⁻¹ : orderPerm).property

def asPerm {f : Pair} (hf : Valid f) : orderPerm := ⟨perm hf, hf.inc false⟩

/-- Descending an increasing permutation is a group homomorphism. -/
def toUnit : orderPerm →* UnitIso where
  toFun p := descend (fromPerm_valid p)
  map_one' := by
    apply OrderIso.ext
    funext t
    obtain ⟨x, rfl⟩ := project_onto t
    rw [descend_project]
    rfl
  map_mul' p q := by
    apply OrderIso.ext
    funext t
    obtain ⟨x, rfl⟩ := project_onto t
    change descend (fromPerm_valid (p * q)) (project x) =
      descend (fromPerm_valid p) (descend (fromPerm_valid q) (project x))
    rw [descend_project, descend_project, descend_project]
    rfl

@[simp] theorem toUnit_project (p : orderPerm) (x : X) :
    toUnit p (project x) = project (p.val x) :=
  descend_project (fromPerm_valid p) x

theorem toUnit_preserves (p : orderPerm) : Keeps (toUnit p) :=
  descend_preserves (fromPerm_valid p)

theorem toUnit_injective : Function.Injective toUnit := by
  intro p q h
  have e := descend_injective (fromPerm_valid p) (fromPerm_valid q) h
  apply Subtype.ext
  apply Equiv.ext
  intro x
  exact congrFun (congrFun e false) x

@[simp] theorem toUnit_asPerm {f : Pair} (hf : Valid f) : toUnit (asPerm hf) = descend hf := by
  apply OrderIso.ext
  funext t
  obtain ⟨x, rfl⟩ := project_onto t
  rw [toUnit_project, descend_project]
  rfl

def dyadicUnit : Subgroup UnitIso where
  carrier := {e | Keeps e}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := by
    intro p q hp hq t
    exact (hp (q t)).trans (hq t)
  inv_mem' := fun hp => Keeps.symm hp

/-- The exact image of descent is the dyadic-preserving order group. -/
def splitEquiv : orderPerm ≃* dyadicUnit where
  toFun p := ⟨toUnit p, toUnit_preserves p⟩
  invFun e := asPerm (lift_valid (show Keeps e.val from e.property))
  left_inv p := by
    apply toUnit_injective
    exact (toUnit_asPerm _).trans (descend_lift _)
  right_inv e := by
    apply Subtype.ext
    exact (toUnit_asPerm _).trans (descend_lift _)
  map_mul' p q := Subtype.ext (map_mul toUnit p q)

/-! ## Extension by the identity -/

def extended (e : UnitIso) (x : ℝ) : ℝ :=
  if hx : x ∈ unitInterval then (e ⟨x, hx⟩ : ℝ) else x

theorem extended_in (e : UnitIso) (t : unitInterval) : extended e t = e t :=
  dite_eq_left t.property

theorem extended_out (e : UnitIso) {x : ℝ} (hx : x ∉ unitInterval) : extended e x = x :=
  dite_eq_right hx

theorem extended_inverse (e : UnitIso) (x : ℝ) : extended e.symm (extended e x) = x := by
  by_cases hx : x ∈ unitInterval
  · have h (t : unitInterval) : extended e.symm (extended e t) = (t : ℝ) := by
      rw [extended_in, extended_in, e.symm_apply_apply]
    exact h ⟨x, hx⟩
  · rw [extended_out e hx, extended_out _ hx]

theorem extended_mono (e : UnitIso) : Monotone (extended e) := by
  intro x y hxy
  by_cases hx : x ∈ unitInterval
  · have ex : extended e x = (e ⟨x, hx⟩ : ℝ) := extended_in e ⟨x, hx⟩
    rw [ex]
    by_cases hy : y ∈ unitInterval
    · have ey : extended e y = (e ⟨y, hy⟩ : ℝ) := extended_in e ⟨y, hy⟩
      rw [ey]
      exact e.monotone (show (⟨x, hx⟩ : unitInterval) ≤ ⟨y, hy⟩ from hxy)
    · rw [extended_out e hy]
      have h : 1 < y := lt_of_not_ge (fun h => hy ⟨hx.1.trans hxy, h⟩)
      exact (e ⟨x, hx⟩).property.2.trans h.le
  · rw [extended_out e hx]
    by_cases hy : y ∈ unitInterval
    · have ey : extended e y = (e ⟨y, hy⟩ : ℝ) := extended_in e ⟨y, hy⟩
      rw [ey]
      have h : x < 0 := lt_of_not_ge (fun h => hx ⟨h, hxy.trans hy.2⟩)
      exact h.le.trans (e ⟨y, hy⟩).property.1
    · rwa [extended_out e hy]

def extend (e : UnitIso) : Line where
  toFun := extended e
  invFun := extended e.symm
  left_inv := extended_inverse e
  right_inv := extended_inverse e.symm
  map_rel_iff' := by
    intro x y
    change extended e x ≤ extended e y ↔ x ≤ y
    refine ⟨fun h => ?_, fun h => extended_mono e h⟩
    have he := extended_mono e.symm h
    rwa [extended_inverse, extended_inverse] at he

theorem extend_in (e : UnitIso) (t : unitInterval) : extend e t = (e t : ℝ) := extended_in e t
theorem extend_out (e : UnitIso) {x : ℝ} (hx : x ∉ unitInterval) : extend e x = x :=
  extended_out e hx

def unitAction : UnitIso →* Line where
  toFun := extend
  map_one' := by
    apply OrderIso.ext
    funext x
    by_cases hx : x ∈ unitInterval
    · exact extend_in 1 ⟨x, hx⟩
    · exact extend_out 1 hx
  map_mul' e f := by
    apply OrderIso.ext
    funext x
    change extend (e * f) x = extend e (extend f x)
    by_cases hx : x ∈ unitInterval
    · have h (t : unitInterval) : extend (e * f) t = extend e (extend f t) := by
        rw [extend_in, extend_in, extend_in]
        rfl
      exact h ⟨x, hx⟩
    · rw [extend_out _ hx, extend_out f hx, extend_out _ hx]

theorem unitAction_injective : Function.Injective unitAction := by
  intro e f h
  apply OrderIso.ext
  funext t
  apply Subtype.ext
  have eq : extend e t = extend f t := congrArg (fun g : Line => g t) h
  rwa [extend_in, extend_in] at eq

theorem unitAction_preserves {e : UnitIso} (he : Keeps e) (x : ℝ) :
    unitAction e x ∈ dyad ↔ x ∈ dyad := by
  change extend e x ∈ dyad ↔ x ∈ dyad
  by_cases hx : x ∈ unitInterval
  · have h (t : unitInterval) : extend e t ∈ dyad ↔ (t : ℝ) ∈ dyad := by
      rw [extend_in]
      exact he t
    exact h ⟨x, hx⟩
  · rw [extend_out _ hx]

def toLine : orderPerm →* Line := unitAction.comp toUnit

theorem toLine_injective : Function.Injective toLine :=
  unitAction_injective.comp toUnit_injective

theorem toLine_preserves (p : orderPerm) (x : ℝ) : toLine p x ∈ dyad ↔ x ∈ dyad :=
  unitAction_preserves (toUnit_preserves p) x

theorem toLine_value (p : orderPerm) (x : X) :
    toLine p (value x) = value (p.val x) := by
  change extend (toUnit p) (project x) = _
  rw [extend_in, toUnit_project]
  rfl

theorem toLine_out (p : orderPerm) {x : ℝ} (hx : x ∉ unitInterval) : toLine p x = x :=
  extend_out _ hx

/-! ## Conjugating a binary action into a bounded chart -/

def onChart (j : Line) : orderPerm →* Line := (MulAut.conj j).toMonoidHom.comp toLine

theorem onChart_apply (j : Line) (p : orderPerm) (x : ℝ) :
    onChart j p x = j (toLine p (j.symm x)) := rfl

theorem onChart_value (j : Line) (p : orderPerm) (x : X) :
    onChart j p (j (value x)) = j (value (p.val x)) := by
  rw [onChart_apply, j.symm_apply_apply, toLine_value]

theorem onChart_injective (j : Line) : Function.Injective (onChart j) :=
  (MulAut.conj j).injective.comp toLine_injective

theorem onChart_preserves {j : Line} (hj : ∀ y, j y ∈ dyad ↔ y ∈ dyad)
    (p : orderPerm) (x : ℝ) : onChart j p x ∈ dyad ↔ x ∈ dyad := by
  rw [onChart_apply, hj, toLine_preserves, ← hj (j.symm x), j.apply_symm_apply]

theorem onChart_out (j : Line) (p : orderPerm) {x : ℝ} (h : x ∉ Set.Icc (j 0) (j 1)) :
    onChart j p x = x := by
  have hx : j.symm x ∉ unitInterval := by
    intro e
    apply h
    have h₁ := j.monotone e.1
    have h₂ := j.monotone e.2
    rw [j.apply_symm_apply] at h₁ h₂
    exact ⟨h₁, h₂⟩
  rw [onChart_apply, toLine_out _ hx, j.apply_symm_apply]

theorem onChart_lo (j : Line) (p : orderPerm) : onChart j p (j 0) = j 0 := by
  have he : p.val low = low := low_fixed (fromPerm_valid p) false
  simpa only [he, value_low] using onChart_value j p low

theorem onChart_hi (j : Line) (p : orderPerm) : onChart j p (j 1) = j 1 := by
  have he : p.val high = high := high_fixed (fromPerm_valid p) false
  simpa only [he, value_high] using onChart_value j p high

/-- Any nondegenerate dyadic interval supports the whole binary order group. -/
theorem chart_action {a b : ℝ} (ha : a ∈ dyad) (hb : b ∈ dyad) (hab : a < b) :
    ∃ (j : Line) (ρ : orderPerm →* Line), TwoPieces j ∧ j 0 = a ∧ j 1 = b ∧
      Function.Injective ρ ∧ (∀ p x, ρ p (j (value x)) = j (value (p.val x))) ∧
      (∀ p x, ρ p x ∈ dyad ↔ x ∈ dyad) ∧ (∀ p x, x ∉ Set.Ioo a b → ρ p x = x) := by
  obtain ⟨j, hj, hl, hr⟩ := interpolate dyad.zero_mem dyad.one_mem ha hb zero_lt_one hab
  refine ⟨j, onChart j, hj, hl, hr, onChart_injective j, onChart_value j,
    onChart_preserves hj.preserves, ?_⟩
  intro p x hx
  subst a b
  by_cases he : x ∈ Set.Icc (j 0) (j 1)
  · rcases he.1.eq_or_lt with e | e
    · rw [← e, onChart_lo]
    rcases he.2.eq_or_lt with h | h
    · rw [h, onChart_hi]
    · exact (hx ⟨e, h⟩).elim
  · exact onChart_out _ _ he

/-! ## Reversal -/

def mirror (x : X) : X := fun i => !(x i)

@[simp] theorem mirror_mirror (x : X) : mirror (mirror x) = x := by
  funext i
  exact Bool.not_not _

theorem mirror_put (u : Word) (x : X) :
    mirror (put u x) = put (u.map Bool.not) (mirror x) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.map_cons, put, put, ← ih]
    funext i
    cases i <;> rfl

theorem mirror_earlier {x y : X} (h : Earlier x y) : Earlier (mirror y) (mirror x) := by
  obtain ⟨i, hi, hx, hy⟩ := h
  exact ⟨i, fun j hj => congrArg Bool.not (hi j hj).symm,
    congrArg Bool.not hy, congrArg Bool.not hx⟩

theorem value_mirror (x : X) : value (mirror x) = 1 - value x := by
  apply eq_sub_of_add_eq
  rw [← value_high]
  let d (z : X) := fun n => finTwoEquiv.symm (z n)
  change Real.ofDigits (d (mirror x)) + Real.ofDigits (d x) = Real.ofDigits (d high)
  unfold Real.ofDigits
  rw [← Summable.tsum_add Real.summable_ofDigitsTerm Real.summable_ofDigitsTerm]
  apply tsum_congr
  intro i
  simp only [Real.ofDigitsTerm, d, mirror, high]
  cases hx : x i <;> norm_num [finTwoEquiv]

theorem project_mirror (x : X) : project (mirror x) = unitInterval.symm (project x) :=
  Subtype.ext (value_mirror x)

def reversePair (f : Pair) : Pair := fun b x => mirror (f b (mirror x))

theorem reversePair_valid {f : Pair} (hf : Valid f) : Valid (reversePair f) := by
  apply valid_of_order
  · intro b x
    simp only [reversePair, mirror_mirror, hf.undo]
  · intro b x y h
    exact mirror_earlier (hf.inc b _ _ (mirror_earlier h))

theorem descend_reverse {f : Pair} (hf : Valid f) (t : unitInterval) :
    descend (reversePair_valid hf) t =
      unitInterval.symm (descend hf (unitInterval.symm t)) := by
  obtain ⟨x, rfl⟩ := project_onto t
  rw [descend_project, ← project_mirror, descend_project, ← project_mirror]
  rfl

#print axioms splitEquiv
#print axioms toLine_injective
#print axioms toLine_preserves
#print axioms chart_action
#print axioms descend_reverse

end

end K2179.Split
