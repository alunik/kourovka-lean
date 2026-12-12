import K2179.UnitAction

/-!
# Inward addresses of closed binary intervals

A real endpoint equality is enough to determine the address used by a binary
restriction. At a lower endpoint the inward address has no same-value
successor. At an upper endpoint it has no same-value predecessor.
-/

namespace K2179.Split

open K2179.Insert K2179.Charts

noncomputable section

variable {x y : X} {f g : Pair} {u v : Word}

@[simp] theorem project_low : project low = 0 := Subtype.ext value_low
@[simp] theorem project_high : project high = 1 := Subtype.ext value_high

theorem put_low_value (u : Word) : value (put u low) = origin u := rfl

theorem put_high_value (u : Word) : value (put u high) = origin u + scale u := by
  rw [value_put, value_high, mul_one]

theorem earlier_iff_map (hf : Valid f) (b : Bool) :
    Earlier (f b x) (f b y) ↔ Earlier x y := by
  refine ⟨fun h => ?_, hf.inc b x y⟩
  have e := hf.inc (!b) _ _ h
  rwa [hf.undo b, hf.undo b] at e

theorem fiber_iff_map (hf : Valid f) (b : Bool) :
    value (f b x) = value (f b y) ↔ value x = value y := by
  refine ⟨fun h => ?_, preserves_fiber hf b⟩
  have e := preserves_fiber hf (!b) h
  rwa [hf.undo b, hf.undo b] at e

theorem mem_cylinder_iff (u : Word) (x : X) :
    x ∈ Set.range (put u) ↔ ¬ Earlier x (put u low) ∧ ¬ Earlier (put u high) x := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [earlier_put, earlier_put]
    constructor
    · intro h
      linarith [value_low, (earlier_bounds h).2.2]
    · intro h
      linarith [value_high, (earlier_bounds h).2.1]
  rintro ⟨hl, hr⟩
  by_contra hn
  have ne : x ≠ put u low := fun h => hn ⟨low, h.symm⟩
  have he := (earlier_total ne).resolve_left hl
  have no : ¬ ∃ y, x = put u y := by
    rintro ⟨y, hy⟩
    exact hn ⟨y, hy.symm⟩
  exact hr ((earlier_replace no high).1.mp he)

theorem inward_low (u : Word) : ¬ LeftAddress (put u low) := by
  rintro ⟨y, he, hv⟩
  have lt : value (put u low) < value (put u high) :=
    (value_put_lt u).mpr (by rw [value_low, value_high]; exact zero_lt_one)
  have mem : y ∈ Set.range (put u) := by
    apply (mem_cylinder_iff u y).mpr
    exact ⟨earlier_asymm he, fun h => by linarith [(earlier_bounds h).1]⟩
  obtain ⟨z, rfl⟩ := mem
  rw [earlier_put] at he
  have v := (value_put_eq u).mp hv
  linarith [value_low, (earlier_bounds he).2.2]

def RightAddress (x : X) : Prop := ∃ y, Earlier y x ∧ value y = value x

theorem inward_high (u : Word) : ¬ RightAddress (put u high) := by
  rintro ⟨y, he, hv⟩
  have lt : value (put u low) < value (put u high) :=
    (value_put_lt u).mpr (by rw [value_low, value_high]; exact zero_lt_one)
  have mem : y ∈ Set.range (put u) := by
    apply (mem_cylinder_iff u y).mpr
    exact ⟨fun h => by linarith [(earlier_bounds h).1], earlier_asymm he⟩
  obtain ⟨z, rfl⟩ := mem
  rw [earlier_put] at he
  have v := (value_put_eq u).mp hv
  linarith [value_high, (earlier_bounds he).2.1]

theorem map_inward_low (hf : Valid f) (b : Bool)
    (h : value (f b (put u low)) = value (put v low)) :
    f b (put u low) = put v low := by
  have nl : ¬ LeftAddress (f b (put u low)) := by
    rintro ⟨z, he, hv⟩
    have el := hf.inc (!b) _ _ he
    have vl := preserves_fiber hf (!b) hv
    rw [hf.undo b] at el vl
    exact inward_low u ⟨_, el, vl⟩
  exact address_ext (project_eq.mpr h) (iff_of_false nl (inward_low v))

theorem map_inward_high (hf : Valid f) (b : Bool)
    (h : value (f b (put u high)) = value (put v high)) :
    f b (put u high) = put v high := by
  have nr : ¬ RightAddress (f b (put u high)) := by
    rintro ⟨z, he, hv⟩
    have el := hf.inc (!b) _ _ he
    have vl := preserves_fiber hf (!b) hv
    rw [hf.undo b] at el vl
    exact inward_high u ⟨_, el, vl⟩
  by_contra hn
  rcases earlier_total hn with h' | h'
  · exact inward_high v ⟨_, h', h⟩
  · exact nr ⟨_, h', h.symm⟩

theorem maps_cylinder_iff (hf : Valid f) (b : Bool)
    (hl : value (f b (put u low)) = value (put v low))
    (hr : value (f b (put u high)) = value (put v high)) (x : X) :
    f b x ∈ Set.range (put v) ↔ x ∈ Set.range (put u) := by
  rw [mem_cylinder_iff, mem_cylinder_iff, ← map_inward_low hf b hl,
    ← map_inward_high hf b hr, earlier_iff_map hf b, earlier_iff_map hf b]

theorem image_put_of_values (hf : Valid f) (b : Bool)
    (hl : value (f b (put u low)) = value (put v low))
    (hr : value (f b (put u high)) = value (put v high)) :
    f b '' Set.range (put u) = Set.range (put v) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (maps_cylinder_iff hf b hl hr _).mpr hz
  · intro hx
    have h : f b (f (!b) x) = x := by simpa only [Bool.not_not] using hf.undo (!b) x
    refine ⟨f (!b) x, (maps_cylinder_iff hf b hl hr _).mp ?_, h⟩
    rwa [h]

/-- The hypotheses involve only two points of the real closed interval. -/
theorem image_put (hf : Valid f)
    (hl : descend hf (cylinder u 0) = cylinder v 0)
    (hr : descend hf (cylinder u 1) = cylinder v 1) :
    f false '' Set.range (put u) = Set.range (put v) := by
  rw [← project_low, cylinder_project, cylinder_project, descend_project] at hl
  rw [← project_high, cylinder_project, cylinder_project, descend_project] at hr
  exact image_put_of_values hf false (project_eq.mp hl) (project_eq.mp hr)

/-- Real chart agreement recovers literal binary equality, including inward endpoints. -/
theorem lift_call (hf : Valid f) (hg : Valid g)
    (h : ∀ t, descend hf (cylinder u t) = cylinder v (descend hg t)) (x : X) :
    f false (put u x) = put v (g false x) := by
  have vals : ∀ z, value (f false (put u z)) = value (put v (g false z)) := by
    intro z
    have hz := h (project z)
    rw [cylinder_project, descend_project, descend_project, cylinder_project] at hz
    exact project_eq.mp hz
  have lowVal := vals low
  have highVal := vals high
  rw [low_fixed hg] at lowVal
  rw [high_fixed hg] at highVal
  obtain ⟨y, hy⟩ := (maps_cylinder_iff hf false lowVal highVal (put u x)).mpr ⟨x, rfl⟩
  let z := g true y
  have gz : g false z = y := hg.undo true y
  have ez : value (f false (put u z)) = value (f false (put u x)) := by
    rw [vals z, gz, hy]
  by_contra hn
  rcases earlier_total hn with he | he
  · have hl : Earlier z x := (earlier_iff_map hg false).mp (by
      rw [gz]
      exact (earlier_put v _ _).mp (by rwa [hy]))
    have hs := hf.inc false _ _ ((earlier_put u z x).mpr hl)
    exact no_middle (earlier_trans hs he) (ez.trans (vals x)) hs he
  · have hr : Earlier x z := (earlier_iff_map hg false).mp (by
      rw [gz]
      exact (earlier_put v _ _).mp (by rwa [hy]))
    have hs := hf.inc false _ _ ((earlier_put u x z).mpr hr)
    exact no_middle (earlier_trans he hs) ((vals x).symm.trans ez.symm) he hs

theorem image_put_on_line (p : orderPerm)
    (hl : toLine p (origin u) = origin v)
    (hr : toLine p (origin u + scale u) = origin v + scale v) :
    p.val '' Set.range (put u) = Set.range (put v) := by
  apply image_put_of_values (fromPerm_valid p) false
  · change value (p.val (put u low)) = value (put v low)
    rw [← toLine_value, put_low_value, put_low_value, hl]
  · change value (p.val (put u high)) = value (put v high)
    rw [← toLine_value, put_high_value, put_high_value, hr]

theorem lift_call_on_line (p q : orderPerm)
    (h : ∀ t : unitInterval, toLine p (origin u + scale u * (t : ℝ)) =
      origin v + scale v * toLine q (t : ℝ)) (x : X) :
    p.val (put u x) = put v (q.val x) := by
  apply lift_call (fromPerm_valid p) (fromPerm_valid q) _ x
  intro t
  apply Subtype.ext
  change (toUnit p (cylinder u t) : ℝ) = (cylinder v (toUnit q t) : ℝ)
  rw [cylinder_affine, ← extend_in, ← extend_in, cylinder_affine]
  exact h t

#print axioms image_put
#print axioms lift_call
#print axioms image_put_on_line
#print axioms lift_call_on_line

end

end K2179.Split
