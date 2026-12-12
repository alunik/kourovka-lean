import K2179.LocalRules
import K2179.Perfect
import K2179.UnitAction

/-!
# The fixed Thompson generators on the labelled line

The affine chart sends [0,1] to [-2,2]. We use the full binary Thompson
group for the two local generators, and its subgroup trivial near both ends
for localization. The small chart J corresponds to the cylinder 10010.
-/

namespace K2179.Static

open K2179.Insert K2179.Rotations K2179.Split K2179.Localized
open K2179.Recurrence K2179.Selectors K2179.LocalRules

noncomputable section

def j : Line where
  toFun x := 4 * x - 2
  invFun x := (x + 2) / 4
  left_inv x := by ring
  right_inv x := by ring
  map_rel_iff' := by
    intro x y
    change 4 * x - 2 ≤ 4 * y - 2 ↔ x ≤ y
    constructor <;> intro h <;> linarith

theorem j_apply (x : ℝ) : j x = 4 * x - 2 := rfl
theorem j_zero : j 0 = -2 := by rw [j_apply]; norm_num
theorem j_one : j 1 = 2 := by rw [j_apply]; norm_num

theorem increasing : F ≤ orderPerm := fun _ hg => (Perfect.good hg).inc

def realF : F →* Line := (onChart j).comp (Subgroup.inclusion increasing)

theorem realF_injective : Function.Injective realF := by
  intro f g he
  exact Subtype.ext (congrArg (fun p : orderPerm => p.val) (onChart_injective j he))

theorem realF_value (f : F) (x : X) :
    realF f (j (value x)) = j (value (f.val x)) :=
  onChart_value j (Subgroup.inclusion increasing f) x

theorem realF_supp (f : F) : Supported I₀ (realF f) := by
  intro x hx
  change onChart j (Subgroup.inclusion increasing f) x = x
  by_cases h : x ∈ Set.Icc (j 0) (j 1)
  · rcases h.1.eq_or_lt with e | e
    · rw [← e, onChart_lo]
    rcases h.2.eq_or_lt with e' | e'
    · rw [e', onChart_hi]
    · rw [j_zero] at e
      rw [j_one] at e'
      exact (hx ⟨e, e'⟩).elim
  · exact onChart_out _ _ h

def copyF (u : Word) : F →* F where
  toFun f := ⟨copy u f.val, copy_mem u f.property⟩
  map_one' := Subtype.ext (map_one (copy u))
  map_mul' f g := Subtype.ext (map_mul (copy u) f.val g.val)

def incl : Perfect.E →* F := Subgroup.inclusion Perfect.E_le

def realE : Perfect.E →* Line := realF.comp incl

def H : Subgroup Line := realE.range

theorem mem_H (g : Perm) (hg : g ∈ Perfect.E) :
    realF ⟨g, Perfect.E_le hg⟩ ∈ H := ⟨⟨g, hg⟩, rfl⟩

theorem copy_in_H {u : Word} (hu : Interior u) (f : F) : realF (copyF u f) ∈ H :=
  mem_H _ (Perfect.copy_E hu f.property)

/-- The two standard generators of the full Thompson group, in the real chart. -/
def basic : Bool → Line
  | false => realF ⟨S, shift_mem⟩
  | true => realF ⟨right S, right_shift_mem⟩

theorem basic_supp (b : Bool) : Supported I₀ (basic b) := by
  cases b <;> exact realF_supp _

theorem realF_generated (f : F) : realF f ∈ Subgroup.closure (Set.range basic) := by
  let G := Subgroup.closure (Set.range basic)
  have h : F ≤ (G.comap (onChart j)).map orderPerm.subtype := by
    unfold F
    rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    constructor
    · refine ⟨⟨S, increasing shift_mem⟩, ?_, rfl⟩
      exact Subgroup.subset_closure (show basic false ∈ Set.range basic from ⟨false, rfl⟩)
    · refine ⟨⟨right S, increasing right_shift_mem⟩, ?_, rfl⟩
      exact Subgroup.subset_closure (show basic true ∈ Set.range basic from ⟨true, rfl⟩)
  obtain ⟨p, hp, he⟩ := h f.property
  have e : p = Subgroup.inclusion increasing f := Subtype.ext he
  rw [e] at hp
  exact hp

theorem H_generated : H ≤ Subgroup.closure (Set.range basic) := by
  rintro _ ⟨g, rfl⟩
  exact realF_generated (incl g)

/-! ## Real actions on cylinders -/

def position (u : Word) (x : X) : ℝ := j (value (put u x))

theorem copy_inside (u : Word) (f : F) (x : X) :
    realF (copyF u f) (position u x) = position u (f.val x) := by
  unfold position
  rw [realF_value]
  exact congrArg (fun z => j (value z)) ((copy_box u f.val).1 x)

theorem copy_outside (u : Word) (f : F) {t : ℝ} (ht : ¬ ∃ x, position u x = t) :
    realF (copyF u f) t = t := by
  by_cases h : t ∈ I₀
  · have ht' : j.symm t ∈ Set.Icc (0 : ℝ) 1 := by
      change -2 < t ∧ t < 2 at h
      change 0 ≤ (t + 2) / 4 ∧ (t + 2) / 4 ≤ 1
      constructor <;> linarith [h.1, h.2]
    obtain ⟨x, hx⟩ := value_onto ht'
    have ex : j (value x) = t := by rw [hx, j.apply_symm_apply]
    have hf : (copyF u f).val x = x := by
      apply (copy_box u f.val).2
      rintro ⟨y, rfl⟩
      exact ht ⟨y, ex⟩
    rw [← ex, realF_value, hf]
  · exact realF_supp _ _ h

theorem translate_copy {u v : Word} {k : ℤ}
    (he : ∀ x, position v x + k = position u x) (f : F) :
    Localized.translate k (realF (copyF u f)) = realF (copyF v f) := by
  apply OrderIso.ext
  funext t
  change realF (copyF u f) (t + k) - k = realF (copyF v f) t
  by_cases h : ∃ x, position v x = t
  · obtain ⟨x, rfl⟩ := h
    rw [he, copy_inside, copy_inside, ← he, add_sub_cancel_right]
  · have hn : ¬ ∃ x, position u x = t + k := by
      rintro ⟨x, hx⟩
      exact h ⟨x, add_right_cancel ((he x).trans hx)⟩
    rw [copy_outside _ _ hn, copy_outside _ _ h, add_sub_cancel_right]

/-! ## The small perfect group and its two neighbours -/

def centre : Word := [true, false, false, true, false]
def west : Word := [false, true, false, true, false]
def east : Word := [true, true, false, true, false]

theorem centre_interior : Interior centre := by simp [Interior, centre]
theorem west_interior : Interior west := by simp [Interior, west]
theorem east_interior : Interior east := by simp [Interior, east]

theorem centre_position (x : X) : position centre x = 1 / 4 + value x / 8 := by
  norm_num [position, centre, j_apply, put, value_cons]
  ring

theorem west_position (x : X) : position west x + (↑(1 : ℤ) : ℝ) = position centre x := by
  norm_num [position, west, centre, j_apply, put, value_cons]
  ring

theorem east_position (x : X) : position east x + (↑(-1 : ℤ) : ℝ) = position centre x := by
  norm_num [position, east, centre, j_apply, put, value_cons]
  ring

theorem centre_supp (f : F) : Supported J (realF (copyF centre f)) := by
  intro t ht
  by_cases h : ∃ x, position centre x = t
  · obtain ⟨x, rfl⟩ := h
    rw [copy_inside]
    rw [centre_position] at ht
    have hx := value_bounds x
    rcases hx.1.eq_or_lt with h₀ | h₀
    · have hl : f.val low = low :=
        low_fixed (fromPerm_valid (Subgroup.inclusion increasing f)) false
      rw [eq_low h₀.symm, hl]
    rcases hx.2.eq_or_lt with h₁ | h₁
    · have hh : f.val high = high :=
        high_fixed (fromPerm_valid (Subgroup.inclusion increasing f)) false
      rw [eq_high h₁, hh]
    · exact (ht ⟨by linarith, by linarith⟩).elim
  · exact copy_outside _ _ h

def smallAction : Perfect.E →* Line := realF.comp ((copyF centre).comp incl)

def K : Subgroup Line := smallAction.range

instance K_perfect : Group.IsPerfect K := by
  let _ : Group.IsPerfect Perfect.E := Subgroup.isPerfect_iff.mpr Perfect.perfect
  exact Group.IsPerfect.range smallAction

theorem K_le : K ≤ H := by
  rintro _ ⟨f, rfl⟩
  exact copy_in_H centre_interior (incl f)

theorem K_supp : ∀ g ∈ K, Supported J g := by
  rintro _ ⟨f, rfl⟩
  exact centre_supp (incl f)

theorem K_moves (k : ℤ) (hk : k.natAbs ≤ 1) : ∀ g ∈ K, Localized.translate k g ∈ H := by
  rintro _ ⟨f, rfl⟩
  change Localized.translate k (realF (copyF centre (incl f))) ∈ H
  rcases (show k = -1 ∨ k = 0 ∨ k = 1 by omega) with rfl | rfl | rfl
  · rw [translate_copy east_position]
    exact copy_in_H east_interior _
  · rw [translate_copy (v := centre) (by intro x; simp)]
    exact copy_in_H centre_interior _
  · rw [translate_copy west_position]
    exact copy_in_H west_interior _

/-- Compress into a proper interior subcylinder. This places the resulting
restriction in E relative to the small chart, including both endpoint germs. -/
theorem H_compress : ∀ g ∈ H, ∃ a ∈ H, a * g * a⁻¹ ∈ K := by
  rintro _ ⟨g, rfl⟩
  have hi : Interior [false, true] := by simp [Interior]
  obtain ⟨h, hh, f, hf, he⟩ :=
    Perfect.compress_copy g.property (centre_interior.append [false, true])
  rw [copy_append] at he
  let a : Perfect.E := ⟨h, hh⟩
  let b : Perfect.E := ⟨copy [false, true] f, Perfect.copy_E hi hf⟩
  have eq : incl (a * g * a⁻¹) = copyF centre (incl b) := Subtype.ext he
  refine ⟨realE a, ⟨a, rfl⟩, b, ?_⟩
  rw [← map_inv, ← map_mul, ← map_mul]
  exact congrArg realF eq.symm

theorem localData : LocalData H K := ⟨K_le, K_supp, K_moves, H_compress⟩

/-- The fixed generators are the copies of the two binary rotations on the
basic atoms. All finite window rules use this same finite family. -/
theorem static_generators {ρ : Labels} (hρ : QuasiPeriodic ρ) :
    ∃ r : ℕ, 1 ≤ r ∧ Spaced ρ r 10 ∧
      ∃ B : Window r × Bool → Line, GeneratorFamily ρ r H basic B :=
  finite_generators localData hρ basic basic_supp H_generated

/-! ## Properties of the actual generators -/

theorem j_preserves (x : ℝ) : j x ∈ Charts.dyad ↔ x ∈ Charts.dyad := by
  have h₂ : (2 : ℝ) ∈ Charts.dyad := by simp
  have h₄ : (4 : ℝ) ∈ Charts.dyad := by simp
  have hq : (1 / 4 : ℝ) ∈ Charts.dyad := by
    have h := Charts.two_pow (-2)
    norm_num at h ⊢
    exact h
  rw [j_apply]
  constructor
  · intro h
    have hx := Charts.dyad.mul_mem hq (Charts.dyad.add_mem h h₂)
    rwa [show (1 / 4 : ℝ) * (4 * x - 2 + 2) = x by ring] at hx
  · exact fun h => Charts.dyad.sub_mem (Charts.dyad.mul_mem h₄ h) h₂

theorem realF_preserves (f : F) (x : ℝ) : realF f x ∈ Charts.dyad ↔ x ∈ Charts.dyad :=
  onChart_preserves j_preserves (Subgroup.inclusion increasing f) x

theorem basic_preserves (i : Bool) (x : ℝ) : basic i x ∈ Charts.dyad ↔ x ∈ Charts.dyad := by
  cases i <;> exact realF_preserves _ _

theorem chart_preserves (p : Site) (x : ℝ) : Localized.chart p x ∈ Charts.dyad ↔ x ∈ Charts.dyad := by
  have hn : (p.1 : ℝ) ∈ Charts.dyad := by simp
  have h (t : ℝ) : (p.1 : ℝ) + t ∈ Charts.dyad ↔ t ∈ Charts.dyad := by
    constructor
    · intro ht
      simpa using Charts.dyad.sub_mem ht hn
    · exact Charts.dyad.add_mem hn
  rw [Localized.chart, h]
  split <;> simp

theorem placed_displacement {C : Set Site} {f g : Line} (h : Placed C I₀ f g) (x : ℝ) :
    |g x - x| ≤ 4 := by
  by_cases hx : x ∈ region C I₀
  · obtain ⟨p, hp, t, ht, rfl⟩ := hx
    have hs := h.supp.maps ht
    rw [h.inside _ hp _ ht]
    change -2 < t ∧ t < 2 at ht
    change -2 < f t ∧ f t < 2 at hs
    unfold Localized.chart
    split <;> rw [abs_le] <;> constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
  · rw [h.outside _ hx]
    norm_num

theorem placed_preserves {C : Set Site} {f g : Line} (h : Placed C I₀ f g)
    (hf : ∀ x, f x ∈ Charts.dyad ↔ x ∈ Charts.dyad) (x : ℝ) :
    g x ∈ Charts.dyad ↔ x ∈ Charts.dyad := by
  by_cases hx : x ∈ region C I₀
  · obtain ⟨p, hp, t, ht, rfl⟩ := hx
    rw [h.inside _ hp _ ht, chart_preserves, hf, chart_preserves]
  · rw [h.outside _ hx]

theorem basic_moves : basic false (-1) = 0 := by
  have h := realF_value ⟨S, shift_mem⟩ (cons false (cons true low))
  change basic false (j (value (cons false (cons true low)))) =
    j (value (S (cons false (cons true low)))) at h
  rw [shift_zero_one] at h
  norm_num [value_cons, j_apply] at h
  exact h

variable {ρ : Labels} {r : ℕ} {B : Window r × Bool → Line}

theorem generator_preserves (hB : GeneratorFamily ρ r H basic B) (i : Window r × Bool)
    (x : ℝ) : B i x ∈ Charts.dyad ↔ x ∈ Charts.dyad :=
  placed_preserves (hB.placed i.1 i.2) (basic_preserves i.2) x

theorem generator_displacement (hB : GeneratorFamily ρ r H basic B) (i : Window r × Bool)
    (x : ℝ) : |B i x - x| ≤ 4 :=
  placed_displacement (hB.placed i.1 i.2) x

def marked (ρ : Labels) (r : ℕ) : Window r × Bool := (word ρ r (doubled (0, true)), false)

theorem generator_moves (hB : GeneratorFamily ρ r H basic B) :
    B (marked ρ r) (-1) = 0 := by
  have h := (hB.placed (word ρ r (doubled (0, true))) false).inside (0, true) rfl (-1)
    (show (-1 : ℝ) ∈ I₀ by norm_num [I₀])
  simpa [Localized.chart, basic_moves, marked] using h

theorem generator_ne_one (hB : GeneratorFamily ρ r H basic B) : B (marked ρ r) ≠ 1 := by
  intro he
  have h := generator_moves hB
  rw [he] at h
  change (-1 : ℝ) = 0 at h
  norm_num at h

theorem realize_window (hB : GeneratorFamily ρ r H basic B) {n : ℕ} {C : Set Site}
    (hw : WindowRule ρ n C) (sep : Separated C I₀) (f : Perfect.E) :
    ∃ g ∈ Subgroup.closure (Set.range B), Placed C I₀ (realE f) g :=
  mem_realized.mp (hB.window hw sep (show realE f ∈ H from ⟨f, rfl⟩))

/-- No local action, group-theoretic, or recurrence hypotheses remain.
The fixed finite family preserves dyadics, has bounded displacement and
contains a specified nonidentity element. -/
theorem static_finite_window :
    ∃ r : ℕ, 1 ≤ r ∧ Spaced ternary r 10 ∧ ∃ B : Window r × Bool → Line,
      GeneratorFamily ternary r H basic B ∧
      B (marked ternary r) ≠ 1 ∧
      (∀ i x, |B i x - x| ≤ 4) ∧
      (∀ i x, B i x ∈ Charts.dyad ↔ x ∈ Charts.dyad) ∧
      ∀ {n C}, WindowRule ternary n C → Separated C I₀ → ∀ f : Perfect.E,
        ∃ g ∈ Subgroup.closure (Set.range B), Placed C I₀ (realE f) g := by
  obtain ⟨r, hr, hs, B, hB⟩ := static_generators ternary_quasiPeriodic
  exact ⟨r, hr, hs, B, hB, generator_ne_one hB, generator_displacement hB,
    generator_preserves hB, fun hw sep => realize_window hB hw sep⟩

#print axioms realF_injective
#print axioms H_generated
#print axioms translate_copy
#print axioms K_perfect
#print axioms localData
#print axioms static_generators
#print axioms generator_moves
#print axioms static_finite_window

end
end K2179.Static
