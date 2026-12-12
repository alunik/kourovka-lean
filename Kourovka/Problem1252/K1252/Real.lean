import K1252.Basic

/-!
The real and integral cases of Section 2.

An elementary alternative to invariance of domain for homogeneous term maps.
At a point x the map of one-sided directional derivatives is again a term map.
It inherits all linear directions, and x is a further linear direction.
Ascending induction on subspaces then gives surjectivity.
-/

set_option autoImplicit false
namespace K1252
namespace RealPL
open Filter Set Topology

variable {ι : Type}

def val (x : ι → ℝ) : Term ι → ℝ
  | .var i => x i
  | .one => 0
  | .mul a b => val x a + val x b
  | .inv a => - val x a
  | .sup a b => max (val x a) (val x b)
  | .inf a b => min (val x a) (val x b)

abbrev act (T : ι → Term ι) (x : ι → ℝ) : ι → ℝ := fun i => val x (T i)

theorem val_eq (x : ι → ℝ) (a : Term ι) :
    (a.eval (fun i => Multiplicative.ofAdd (x i))).toAdd = val x a := by
  induction a with
  | var | one => rfl
  | mul a b ha hb => rw [Term.eval, toAdd_mul, ha, hb, val]
  | inv a ha => rw [Term.eval, toAdd_inv, ha, val]
  | sup a b ha hb =>
    rw [val, ← ha, ← hb]
    rfl
  | inf a b ha hb =>
    rw [val, ← ha, ← hb]
    rfl

theorem continuous_val (a : Term ι) : Continuous (fun x : ι → ℝ => val x a) := by
  induction a with
  | var i => exact continuous_apply i
  | one => exact continuous_const
  | mul _ _ ha hb => exact ha.add hb
  | inv _ ha => exact ha.neg
  | sup _ _ ha hb => exact ha.max hb
  | inf _ _ ha hb => exact ha.min hb

theorem homogeneous_val (a : Term ι) (x : ι → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    val (r • x) a = r * val x a := by
  induction a with
  | var => rfl
  | one => simp [val]
  | mul _ _ ha hb => simp only [val, ha, hb, mul_add]
  | inv _ ha => simp only [val, ha, mul_neg]
  | sup _ _ ha hb => simp only [val, ha, hb, mul_max_of_nonneg _ _ hr]
  | inf _ _ ha hb => simp only [val, ha, hb, mul_min_of_nonneg _ _ hr]

theorem continuous_act (T : ι → Term ι) : Continuous (act T) :=
  continuous_pi (fun i => continuous_val (T i))

theorem homogeneous (T : ι → Term ι) (x : ι → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    act T (r • x) = r • act T x :=
  funext (fun i => homogeneous_val (T i) x hr)

@[simp] theorem act_zero (T : ι → Term ι) : act T 0 = 0 := by
  simpa only [zero_smul] using homogeneous T 0 (le_refl (0 : ℝ))

/-- Resolve each strict comparison at the base point. Retain ties as lattice operations. -/
noncomputable def slope (x : ι → ℝ) : Term ι → Term ι
  | .var i => .var i
  | .one => .one
  | .mul a b => .mul (slope x a) (slope x b)
  | .inv a => .inv (slope x a)
  | .sup a b =>
    if val x a < val x b then slope x b else
    if val x b < val x a then slope x a else .sup (slope x a) (slope x b)
  | .inf a b =>
    if val x a < val x b then slope x a else
    if val x b < val x a then slope x b else .inf (slope x a) (slope x b)

noncomputable abbrev tangent (T : ι → Term ι) (x : ι → ℝ) := fun i => slope x (T i)

theorem radial_val (x v : ι → ℝ) (r : ℝ) (a : Term ι) :
    val (v + r • x) (slope x a) = val v (slope x a) + r * val x a := by
  induction a with
  | var => rfl
  | one => simp [slope, val]
  | mul _ _ ha hb => simp only [slope, val, ha, hb]; ring
  | inv _ ha => simp only [slope, val, ha]; ring
  | sup a b ha hb =>
    rcases lt_trichotomy (val x a) (val x b) with h|h|h
    · simp only [slope, ite_eq_left h, hb, val, max_eq_right h.le]
    · simp only [slope, h, lt_self_iff_false, ite_false, val, ha, hb, max_self,
        max_add_add_right]
    · simp only [slope, ite_eq_right (not_lt_of_ge h.le), ite_eq_left h, ha, val, max_eq_left h.le]
  | inf a b ha hb =>
    rcases lt_trichotomy (val x a) (val x b) with h|h|h
    · simp only [slope, ite_eq_left h, ha, val, min_eq_left h.le]
    · simp only [slope, h, lt_self_iff_false, ite_false, val, ha, hb, min_self,
        min_add_add_right]
    · simp only [slope, ite_eq_right (not_lt_of_ge h.le), ite_eq_left h, hb, val, min_eq_right h.le]

theorem radial (T : ι → Term ι) (x v : ι → ℝ) (r : ℝ) :
    act (tangent T x) (v + r • x) = act (tangent T x) v + r • act T x :=
  funext (fun i => radial_val x v r (T i))

theorem strict_germ (x v : ι → ℝ) {a b : Term ι} (h : val x a < val x b) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, val (x + t • v) a < val (x + t • v) b := by
  have hc : Continuous (fun t : ℝ => x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using (hc.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto
  exact ((continuous_val a).continuousAt.tendsto.comp ht).eventually_lt
    ((continuous_val b).continuousAt.tendsto.comp ht) h

theorem germ_val (x v : ι → ℝ) (a : Term ι) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, val (x + t • v) a = val x a + t * val v (slope x a) := by
  induction a with
  | var => exact Eventually.of_forall fun _ => rfl
  | one => exact Eventually.of_forall fun _ => by simp [slope, val]
  | mul _ _ ha hb =>
    filter_upwards [ha, hb] with t h₁ h₂
    simp only [slope, val, h₁, h₂]
    ring
  | inv _ ha =>
    filter_upwards [ha] with t h₁
    simp only [slope, val, h₁]
    ring
  | sup a b ha hb =>
    rcases lt_trichotomy (val x a) (val x b) with h|h|h
    · filter_upwards [strict_germ x v h, hb] with t h' hb'
      rw [val, max_eq_right h'.le, hb', val, max_eq_right h.le, slope, ite_eq_left h]
    · filter_upwards [ha, hb, self_mem_nhdsWithin] with t h₁ h₂ ht
      have ht' : 0 ≤ t := le_of_lt ht
      simp only [slope, h, lt_self_iff_false, ite_false, val, h₁, h₂, max_self, max_add_add_left,
        mul_max_of_nonneg _ _ ht']
    · filter_upwards [strict_germ x v h, ha] with t h' ha'
      rw [val, max_eq_left h'.le, ha', val, max_eq_left h.le, slope, ite_eq_right (not_lt_of_ge h.le),
        ite_eq_left h]
  | inf a b ha hb =>
    rcases lt_trichotomy (val x a) (val x b) with h|h|h
    · filter_upwards [strict_germ x v h, ha] with t h' ha'
      rw [val, min_eq_left h'.le, ha', val, min_eq_left h.le, slope, ite_eq_left h]
    · filter_upwards [ha, hb, self_mem_nhdsWithin] with t h₁ h₂ ht
      have ht' : 0 ≤ t := le_of_lt ht
      simp only [slope, h, lt_self_iff_false, ite_false, val, h₁, h₂, min_self, min_add_add_left,
        mul_min_of_nonneg _ _ ht']
    · filter_upwards [strict_germ x v h, hb] with t h' hb'
      rw [val, min_eq_right h'.le, hb', val, min_eq_right h.le, slope, ite_eq_right (not_lt_of_ge h.le),
        ite_eq_left h]

variable [Finite ι]

theorem germ (T : ι → Term ι) (x v : ι → ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, act T (x + t • v) = act T x + t • act (tangent T x) v := by
  have h := (eventually_all.mpr fun i => germ_val x v (T i))
  exact h.mono fun _ H => funext H

/-- Directions along which the entire map commutes with translations. -/
def dirs (T : ι → Term ι) : Submodule ℝ (ι → ℝ) where
  carrier := {x | ∀ (v : ι → ℝ) (r : ℝ), act T (v + r • x) = act T v + r • act T x}
  zero_mem' := by intro v r; simp
  add_mem' := by
    intro a b ha hb v r
    have hab : act T (a + b) = act T a + act T b := by simpa using hb a (1 : ℝ)
    rw [hab, smul_add, ← add_assoc, hb, ha, smul_add, add_assoc]
  smul_mem' := by
    intro c a ha v r
    have hca : act T (c • a) = c • act T a := by simpa using ha 0 c
    rw [hca, smul_smul, ha, smul_smul]

omit [Finite ι] in
theorem dir_apply (T : ι → Term ι) {u : ι → ℝ} (hu : u ∈ dirs T) (v : ι → ℝ) (r : ℝ) :
    act T (v + r • u) = act T v + r • act T u := hu v r

omit [Finite ι] in
theorem origin_dir (T : ι → Term ι) (x : ι → ℝ) : x ∈ dirs (tangent T x) := by
  have h : act (tangent T x) x = act T x := by simpa using radial T x 0 1
  intro v r
  rw [h, radial]

theorem dirs_mono (T : ι → Term ι) (x : ι → ℝ) : dirs T ≤ dirs (tangent T x) := by
  intro u hu
  have hd (v : ι → ℝ) (r : ℝ) :
      act (tangent T x) (v + r • u) = act (tangent T x) v + r • act T u := by
    obtain ⟨t, h₁, h₂, ht⟩ :=
      ((germ T x (v + r • u)).and ((germ T x v).and
        (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin))).exists
    apply smul_right_injective (ι → ℝ) ht.ne'
    dsimp only
    apply add_left_cancel (a := act T x)
    rw [← h₁, smul_add, ← add_assoc, smul_smul, dir_apply T hu, h₂, add_assoc,
        smul_add, smul_smul]
  have hdu : act (tangent T x) u = act T u := by simpa using hd 0 1
  intro v r
  rw [hdu, hd]

theorem germ_split {T S : ι → Term ι} (h : Function.LeftInverse (act S) (act T))
    (x : ι → ℝ) :
    Function.LeftInverse (act (tangent S (act T x))) (act (tangent T x)) := by
  intro v
  obtain ⟨t, h₁, h₂, ht⟩ :=
    ((germ T x v).and ((germ S (act T x) (act (tangent T x) v)).and
      (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin))).exists
  apply smul_right_injective (ι → ℝ) ht.ne'
  apply add_left_cancel (a := x)
  rw [← h₁, h _, h _] at h₂
  exact h₂.symm

/-- At the last point of the image on a segment heading for a missed value,
the directional map cannot be onto. -/
theorem boundary {T S : ι → Term ι} (h : Function.LeftInverse (act S) (act T))
    {b : ι → ℝ} (hb : act T (act S b) ≠ b)
    (hi : ∀ u : ι → ℝ, u ∉ dirs T → Function.Surjective (act (tangent T u)))
    (x : ι → ℝ) :
    ∃ (t : ℝ) (u : ι → ℝ), 0 ≤ t ∧ t < 1 ∧ u ∈ dirs T ∧
      act T u = (1 - t) • act T x + t • b := by
  let p (r : ℝ) := (1 - r) • act T x + r • b
  have cp : Continuous p := by unfold p; fun_prop
  let K := Icc (0 : ℝ) 1 ∩ {r | act T (act S (p r)) = p r}
  have closed : IsClosed K :=
    isClosed_Icc.inter (isClosed_eq ((continuous_act T).comp ((continuous_act S).comp cp)) cp)
  have h0 : (0 : ℝ) ∈ K := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    change act T (act S (p 0)) = p 0
    simp only [p, sub_zero, one_smul, zero_smul, add_zero, h x]
  have hK : BddAbove K := ⟨1, fun _ hr => hr.1.2⟩
  let t := sSup K
  have ht : t ∈ K := closed.csSup_mem ⟨0, h0⟩ hK
  let u := act S (p t)
  have hu : act T u = p t := ht.2
  have lt : t < 1 := by
    apply lt_of_le_of_ne ht.1.2
    intro he
    have hp : p t = b := by simp [p, he]
    apply hb
    rw [← hp]
    exact hu
  refine ⟨t, u, ht.1.1, lt, ?_, hu⟩
  by_contra hnu
  obtain ⟨w, hw⟩ := hi u hnu (b - act T x)
  have small : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 (1 - t) :=
    Ioo_mem_nhdsGT (sub_pos.mpr lt)
  obtain ⟨r, hr, r₀, r₁⟩ := ((germ T u w).and small).exists
  have eq : act T (u + r • w) = p (t + r) := by
    rw [hr, hu, hw]
    unfold p
    module
  have hmem : t + r ∈ K := by
    refine ⟨⟨add_nonneg ht.1.1 r₀.le, by linarith⟩, ?_⟩
    change act T (act S (p (t+r))) = p (t+r)
    rw [← eq, h _]
  exact (not_lt_of_ge (show t + r ≤ t from le_csSup hK hmem)) (lt_add_of_pos_right t r₀)

/-- If a value b were absent, take the two segments from T(x) and T(-x) to b.
Eliminating b from their final image points makes x a linear direction. -/
theorem all_dirs {T S : ι → Term ι} (h : Function.LeftInverse (act S) (act T))
    {b : ι → ℝ} (hb : act T (act S b) ≠ b)
    (hi : ∀ u : ι → ℝ, u ∉ dirs T → Function.Surjective (act (tangent T u)))
    (x : ι → ℝ) : x ∈ dirs T := by
  obtain ⟨t, u, ht, ht', hu, hu'⟩ := boundary h hb hi x
  obtain ⟨s, v, hs, hs', hv, hv'⟩ := boundary h hb hi (-x)
  rcases ht.eq_or_lt with h0 | ht0
  · have : u = x := h.injective (by simpa [← h0] using hu')
    exact this ▸ hu
  let c := s * (1 - t)
  let d := t * (1 - s)
  have hc : 0 ≤ c := mul_nonneg hs (sub_nonneg.mpr ht'.le)
  have hd : 0 < d := mul_pos ht0 (sub_pos.mpr hs')
  have he : c • x + (-s) • u = d • (-x) + (-t) • v := by
    apply h.injective
    rw [dir_apply T hu, dir_apply T hv, homogeneous T x hc, homogeneous T (-x) hd.le,
      hu', hv']
    unfold c d
    module
  apply ((dirs T).smul_mem_iff (add_pos_of_nonneg_of_pos hc hd).ne').mp
  have he' : (c + d) • x = s • u + (-t) • v := by
    calc
      (c + d) • x = (c • x + (-s) • u) + s • u - d • (-x) := by module
      _ = s • u + (-t) • v := by rw [he]; module
  rw [he']
  exact (dirs T).add_mem ((dirs T).smul_mem _ hu) ((dirs T).smul_mem _ hv)

theorem surjective_of_dirs {T S : ι → Term ι} (h : Function.LeftInverse (act S) (act T))
    (hall : ∀ x, x ∈ dirs T) : Function.Surjective (act T) := by
  let f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := act T
      map_add' := fun x y => by simpa using dir_apply T (hall y) x 1
      map_smul' := fun r x => by simpa using dir_apply T (hall x) 0 r }
  exact LinearMap.surjective_of_injective (f := f) h.injective

theorem onto_aux (H : Submodule ℝ (ι → ℝ)) :
    ∀ (T S : ι → Term ι), dirs T = H → Function.LeftInverse (act S) (act T) →
      Function.Surjective (act T) := by
  induction H using WellFoundedGT.induction with
  | ind H ih =>
    intro T S hH h
    have hi (u : ι → ℝ) (hu : u ∉ dirs T) : Function.Surjective (act (tangent T u)) := by
      have lt : dirs T < dirs (tangent T u) :=
        lt_of_le_not_ge (dirs_mono T u) (fun le => hu (le (origin_dir T u)))
      exact ih _ (hH ▸ lt) _ _ rfl (germ_split h u)
    intro b
    by_cases hb : act T (act S b) = b
    · exact ⟨_, hb⟩
    exact surjective_of_dirs h (all_dirs h hb hi) b

theorem reverse_act {T S : ι → Term ι} (h : Function.LeftInverse (act S) (act T))
    (b : ι → ℝ) : act T (act S b) = b := by
  obtain ⟨x, rfl⟩ := onto_aux _ T S rfl h b
  rw [h _]

end RealPL

namespace RealPL
variable {ι : Type}

theorem run_real (T : ι → Term ι) (x : ι → Multiplicative ℝ) :
    (Multiplicative.toAdd ∘ run T x) = act T (Multiplicative.toAdd ∘ x) := by
  funext i
  exact val_eq (fun j => (x j).toAdd) (T i)

noncomputable def asReal (z : Multiplicative ℤ) : ℝ := (z.toAdd : ℝ)

theorem val_int (x : ι → Multiplicative ℤ) (a : Term ι) :
    asReal (a.eval x) = val (asReal ∘ x) a := by
  unfold asReal
  induction a with
  | var => rfl
  | one => simp [Term.eval, val]
  | mul a b ha hb => rw [Term.eval, toAdd_mul, Int.cast_add, ha, hb, val]
  | inv a ha => rw [Term.eval, toAdd_inv, Int.cast_neg, ha, val]
  | sup a b ha hb =>
    rw [val, ← ha, ← hb, ← Int.cast_max]
    rfl
  | inf a b ha hb =>
    rw [val, ← ha, ← hb, ← Int.cast_min]
    rfl

theorem run_int (T : ι → Term ι) (x : ι → Multiplicative ℤ) :
    asReal ∘ run T x = act T (asReal ∘ x) :=
  funext fun i => val_int x (T i)

theorem from_split {T S : ι → Term ι} (h : Split T S) :
    Function.LeftInverse (act S) (act T) := by
  intro x
  let z := Multiplicative.ofAdd ∘ x
  have he := congrArg (fun y => Multiplicative.toAdd ∘ y) (h z)
  change Multiplicative.toAdd ∘ run S (run T z) = Multiplicative.toAdd ∘ z at he
  rw [run_real, run_real] at he
  exact he
end RealPL

open RealPL
variable {ι : Type} [Finite ι] {T S : ι → Term ι}

/-- Every finite split pair acts by mutually inverse maps on real translations. -/
theorem Split.real (h : Split T S) (y : ι → Multiplicative ℝ) : run T (run S y) = y := by
  have he : Multiplicative.toAdd ∘ run T (run S y) = Multiplicative.toAdd ∘ y := by
    rw [run_real, run_real, reverse_act (from_split h)]
  funext i
  exact Multiplicative.toAdd.injective (congrFun he i)

/-- Restrict the real result to integer translations. -/
theorem Split.int (h : Split T S) (y : ι → Multiplicative ℤ) : run T (run S y) = y := by
  have he : asReal ∘ run T (run S y) = asReal ∘ y := by
    rw [run_int, run_int, reverse_act (from_split h)]
  funext i
  exact Multiplicative.toAdd.injective (Int.cast_injective (α := ℝ) (congrFun he i))

#print axioms Split.real
#print axioms Split.int

end K1252

