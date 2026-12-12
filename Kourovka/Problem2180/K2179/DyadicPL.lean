import K2179.Inward
import K2179.Static

/-!
# Finite dyadic piecewise linear maps and binary prefix replacements

The inductive presentation allows arbitrary finite subdivisions at dyadic
points. A sufficiently fine uniform binary grid refines every such subdivision
and maps each cell onto a single standard cell. Using the inward addresses at
both ends of every cell, this gives the binary characterization of Thompson's
group on the real interval.
-/

namespace K2179.DyadicPL

open K2179.Insert K2179.Charts K2179.Split

noncomputable section

/-- Finite subdivision of a closed interval. Each affine formula holds at both
ends. The exterior endpoints need not be dyadic. -/
inductive PL (f : ℝ → ℝ) : ℝ → ℝ → Prop
  | affine {a b : ℝ} (k : ℤ) (c : ℝ) (hc : c ∈ dyad)
      (eq : ∀ x ∈ Set.Icc a b, f x = (2 : ℝ)^k * x + c) : PL f a b
  | glue {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) (hm : m ∈ dyad)
      (left : PL f a m) (right : PL f m b) : PL f a b

/-- Locally finite dyadic PL on the line. -/
def Global (f : ℝ → ℝ) : Prop := ∀ a b, PL f a b

variable {a b c d u v x : ℝ} {f g : ℝ → ℝ}

theorem PL.preserves (h : PL f a b) (hx : x ∈ Set.Icc a b) : f x ∈ dyad ↔ x ∈ dyad := by
  induction h with
  | affine k w hw eq =>
    rw [eq _ hx]
    constructor
    · intro hy
      have h' := dyad.mul_mem (two_pow (-k)) (dyad.sub_mem hy hw)
      rw [add_sub_cancel_right, zpow_neg, inv_mul_cancel_left₀ (by positivity)] at h'
      exact h'
    · exact fun hy => dyad.add_mem (dyad.mul_mem (two_pow k) hy) hw
  | @glue a m b ham hmb hm l r ih₁ ih₂ =>
    rcases le_total x m with h'|h'
    · exact ih₁ ⟨hx.1, h'⟩
    · exact ih₂ ⟨h', hx.2⟩

theorem PL.congr (h : PL f a b) (he : Set.EqOn f g (Set.Icc a b)) : PL g a b := by
  induction h with
  | affine k w hw eq =>
    exact .affine k w hw fun x hx => (he hx).symm.trans (eq x hx)
  | glue ham hmb hm l r ih₁ ih₂ =>
    exact .glue ham hmb hm (ih₁ fun _ hx => he ⟨hx.1, hx.2.trans hmb⟩)
      (ih₂ fun _ hx => he ⟨ham.trans hx.1, hx.2⟩)

theorem PL.restrict (h : PL f a b) (hau : a ≤ u) (hvb : v ≤ b) : PL f u v := by
  induction h generalizing u v with
  | affine k w hw eq =>
    exact .affine k w hw fun x hx => eq x ⟨hau.trans hx.1, hx.2.trans hvb⟩
  | @glue a m b ham hmb hm l r ih₁ ih₂ =>
    rcases le_total v m with e|e
    · exact ih₁ hau e
    rcases le_total m u with h'|h'
    · exact ih₂ h' hvb
    exact .glue h' e hm (ih₁ hau le_rfl) (ih₂ le_rfl hvb)

theorem PL.fixed (he : ∀ x ∈ Set.Icc a b, f x = x) : PL f a b :=
  .affine 0 0 dyad.zero_mem fun x hx => by simpa using he x hx

theorem PL.post (h : PL f a b) (k : ℤ) (w : ℝ) (hw : w ∈ dyad) :
    PL (fun x => (2 : ℝ)^k * f x + w) a b := by
  induction h with
  | affine i z hz eq =>
    refine .affine (k + i) (2^k * z + w) (dyad.add_mem (dyad.mul_mem (two_pow k) hz) hw) ?_
    intro x hx
    rw [eq _ hx, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  | glue ham hmb hm l r ih₁ ih₂ => exact .glue ham hmb hm ih₁ ih₂

variable {j k : Line}

theorem PL.pull (hg : PL g c d) (j : Line) (hj : PL j (j.symm c) (j.symm d)) :
    PL (g ∘ j) (j.symm c) (j.symm d) := by
  induction hg with
  | @affine c d i w hw eq =>
    apply (hj.post i w hw).congr
    intro x hx
    exact (eq (j x) ⟨by simpa using j.monotone hx.1, by simpa using j.monotone hx.2⟩).symm
  | @glue c m d hcm hmd hm l r ih₁ ih₂ =>
    have h₁ := j.symm.monotone hcm
    have h₂ := j.symm.monotone hmd
    have hm' : j.symm m ∈ dyad := (hj.preserves ⟨h₁,h₂⟩).mp (by simpa using hm)
    exact .glue h₁ h₂ hm' (ih₁ (hj.restrict le_rfl h₂)) (ih₂ (hj.restrict h₁ le_rfl))

theorem PL.comp (hg : PL g (j a) (j b)) (hj : PL j a b) : PL (g ∘ j) a b := by
  simpa only [OrderIso.symm_apply_apply] using
    hg.pull j (by simpa only [OrderIso.symm_apply_apply] using hj)

theorem PL.inverse (hj : PL j a b) : PL j.symm (j a) (j b) := by
  induction hj with
  | @affine a b i w hw eq =>
    refine .affine (-i) (-(2^(-i) * w)) (dyad.neg_mem (dyad.mul_mem (two_pow _) hw)) ?_
    intro x hx
    have h' := eq (j.symm x) ⟨by simpa using j.symm.monotone hx.1,
      by simpa using j.symm.monotone hx.2⟩
    rw [OrderIso.apply_symm_apply] at h'
    calc
      _ = (2 : ℝ)^(-i) * (2^i * j.symm x) := by
        rw [zpow_neg, inv_mul_cancel_left₀ (by positivity)]
      _ = _ := by rw [← sub_eq_of_eq_add h']; ring
  | glue ham hmb hm l r ih₁ ih₂ =>
    exact .glue (j.monotone ham) (j.monotone hmb)
      ((l.preserves ⟨ham,le_rfl⟩).mpr hm) ih₁ ih₂

theorem Global.preserves (h : Global f) (x : ℝ) : f x ∈ dyad ↔ x ∈ dyad :=
  (h x x).preserves ⟨le_rfl, le_rfl⟩

theorem Global.comp (hg : Global g) (hj : Global j) : Global (g ∘ j) :=
  fun a b => (hg (j a) (j b)).comp (hj a b)

theorem Global.inverse (hj : Global j) : Global j.symm := by
  intro a b
  simpa only [OrderIso.apply_symm_apply] using (hj (j.symm a) (j.symm b)).inverse

theorem Global.mul (hk : Global k) (hj : Global j) : Global ⇑(k * j) := hk.comp hj

theorem Global.inv (hj : Global j) : Global ⇑(j⁻¹) := hj.inverse

theorem twoPieces (h : TwoPieces j) : Global j := by
  obtain ⟨n, t, u, v, ht, hu, hv, hl, hr⟩ := h
  intro a b
  have left {x y : ℝ} (hy : y ≤ t) : PL j x y :=
    .affine (n+1) u hu fun z hz => hl _ (hz.2.trans hy)
  have right {x y : ℝ} (hx : t ≤ x) : PL j x y :=
    .affine n v hv fun z hz => hr _ (hx.trans hz.1)
  rcases le_total b t with hb|hb
  · exact left hb
  rcases le_total t a with ha|ha
  · exact right ha
  exact .glue ha hb ht (left le_rfl) (right le_rfl)

theorem PL.extend_fixed (h : PL f a b) (hab : a ≤ b) (ha : a ∈ dyad) (hb : b ∈ dyad)
    (hl : ∀ x, x ≤ a → f x = x) (hr : ∀ x, b ≤ x → f x = x) : Global f := by
  intro u v
  have h₁ : PL f (min u a) a := .fixed fun x hx => hl x hx.2
  have h₂ : PL f b (max b v) := .fixed fun x hx => hr x hx.1
  exact (PL.glue (min_le_right u a) (hab.trans (le_max_left b v)) ha h₁
    (.glue hab (le_max_left b v) hb h h₂)).restrict (min_le_left u a) (le_max_right b v)

/-! ## Alignment with the binary grid -/

def Grid (n : ℕ) (x : ℝ) : Prop := ∃ z : ℤ, (2 : ℝ)^n * x = z

theorem Grid.raise {m n : ℕ} (h : Grid n x) (e : n ≤ m) : Grid m x := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le e
  refine ⟨z * 2^i, ?_⟩
  push_cast
  rw [pow_add, ← hz]
  ring

theorem grid_origin (u : Word) : Grid u.length (origin u) := by
  induction u with
  | nil => exact ⟨0, by simp [origin, put]⟩
  | cons a u ih =>
    obtain ⟨z, hz⟩ := ih
    have h : origin (a :: u) = ((if a then 1 else 0) + origin u) / 2 :=
      value_cons a (put u low)
    cases a
    · refine ⟨z, ?_⟩
      rw [h, List.length_cons, pow_succ]
      norm_num
      linarith
    · refine ⟨z + 2^u.length, ?_⟩
      rw [h, List.length_cons, pow_succ]
      norm_num
      linarith

theorem grid_avoids (u : Word) (hx : Grid u.length x) :
    origin u + scale u ≤ x ∨ x ≤ origin u := by
  obtain ⟨z,hz⟩ := grid_origin u
  obtain ⟨w,hw⟩ := hx
  have hp : 0 < (2 : ℝ)^u.length := by positivity
  by_cases e : w ≤ z
  · right
    apply le_of_mul_le_mul_left _ hp
    rw [hw,hz]
    exact_mod_cast e
  left
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add, hz, hw, scale, mul_inv_cancel₀ hp.ne']
  exact_mod_cast (show z + 1 ≤ w by omega)

theorem grid_cell (n : ℕ) (hx : Grid n x) (h₀ : 0 ≤ x) (h₁ : x < 1) :
    ∃ u : Word, u.length = n ∧ origin u = x := by
  induction n generalizing x with
  | zero =>
    obtain ⟨z, hz⟩ := hx
    simp only [pow_zero, one_mul] at hz
    rw [hz] at h₀ h₁ ⊢
    have hz₀ : 0 ≤ z := by exact_mod_cast h₀
    have hz₁ : z < 1 := by exact_mod_cast h₁
    have : z = 0 := by omega
    exact ⟨[], rfl, by simp [this, origin, put]⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := hx
    rw [pow_succ] at hz
    rcases lt_or_ge (2 * x) 1 with h|h
    · have hc : Grid n (2*x) := ⟨z, by rw [← mul_assoc, hz]⟩
      obtain ⟨u,hu,eu⟩ := ih hc (by linarith) h
      refine ⟨false :: u, by simp [hu], ?_⟩
      rw [show origin (false :: u) = ((if false then 1 else 0) + origin u)/2 from
        value_cons false (put u low), eu]
      norm_num
    · have hc : Grid n (2*x-1) := by
        refine ⟨z - 2^n, ?_⟩
        push_cast
        rw [mul_sub, ← mul_assoc, hz, mul_one]
      obtain ⟨u,hu,eu⟩ := ih hc (by linarith) (by linarith)
      refine ⟨true :: u, by simp [hu], ?_⟩
      rw [show origin (true :: u) = ((if true then 1 else 0) + origin u)/2 from
        value_cons true (put u low), eu]
      norm_num

theorem scale_zpow (u : Word) : scale u = (2 : ℝ)^(-(u.length : ℤ)) := by
  rw [zpow_neg, zpow_natCast]
  rfl

/-- A fixed affine piece gives a single prefix replacement on every
sufficiently small cell in its domain, provided the image stays in [0,1]. -/
theorem deep_affine (i : ℤ) (w : ℝ) (hw : w ∈ dyad)
    (eq : ∀ x ∈ Set.Icc a b, f x = (2 : ℝ)^i * x + w)
    (hr : Set.MapsTo f (Set.Icc a b) (Set.Icc 0 1)) :
    ∃ n : ℕ, ∀ u : Word, n ≤ u.length → cell u ⊆ Set.Icc a b →
      ∃ v : Word, ∀ t : unitInterval, f (origin u + scale u * (t : ℝ)) =
        origin v + scale v * (t : ℝ) := by
  obtain ⟨d,hd⟩ : ∃ d, Grid d w := denominator hw
  refine ⟨d + i.toNat, ?_⟩
  intro u hu hsub
  let m := ((u.length : ℤ) - i).toNat
  have hm : (m : ℤ) = (u.length : ℤ) - i := by unfold m; omega
  have hd' : d ≤ m := by omega
  have hpow : (2 : ℝ)^m * 2^i = 2^u.length := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hm, sub_add_cancel,
      zpow_natCast]
  have hs : (2 : ℝ)^i * scale u = ((2 : ℝ)^m)⁻¹ := by
    rw [scale_zpow, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show i + -(u.length : ℤ) = -(m : ℤ) by omega, zpow_neg, zpow_natCast]
  have grid : Grid m (f (origin u)) := by
    obtain ⟨z,hz⟩ := grid_origin u
    obtain ⟨z',hz'⟩ := hd.raise hd'
    refine ⟨z + z', ?_⟩
    rw [eq _ (hsub ⟨le_rfl, le_add_of_nonneg_right (scale_pos u).le⟩),
      mul_add, ← mul_assoc, hpow, hz, hz', Int.cast_add]
  have h₀ : origin u ∈ Set.Icc a b :=
    hsub ⟨le_rfl, le_add_of_nonneg_right (scale_pos u).le⟩
  have h₁ : origin u + scale u ∈ Set.Icc a b :=
    hsub ⟨le_add_of_nonneg_right (scale_pos u).le, le_rfl⟩
  have lt : f (origin u) < 1 := by
    apply lt_of_lt_of_le _ (hr h₁).2
    rw [eq _ h₀, eq _ h₁]
    linarith [mul_pos (show 0 < (2 : ℝ)^i by positivity) (scale_pos u)]
  obtain ⟨v, hv, ev⟩ := grid_cell m grid (hr h₀).1 lt
  refine ⟨v, fun t => ?_⟩
  have ht := cell_mem u t
  rw [cylinder_affine] at ht
  rw [ev, show scale v = ((2 : ℝ)^m)⁻¹ by rw [scale, hv], ← hs, eq _ h₀, eq _ (hsub ht)]
  ring

theorem PL.deep (h : PL f a b) (hr : Set.MapsTo f (Set.Icc a b) (Set.Icc 0 1)) :
    ∃ n : ℕ, ∀ u : Word, n ≤ u.length → cell u ⊆ Set.Icc a b →
      ∃ v : Word, ∀ t : unitInterval, f (origin u + scale u * (t : ℝ)) =
        origin v + scale v * (t : ℝ) := by
  induction h with
  | affine i w hw eq => exact deep_affine i w hw eq hr
  | @glue a m b ham hmb hm l r ih₁ ih₂ =>
    obtain ⟨d,hd⟩ : ∃ d, Grid d m := denominator hm
    obtain ⟨n₁,h₁⟩ := ih₁ fun _ hx => hr ⟨hx.1, hx.2.trans hmb⟩
    obtain ⟨n₂,h₂⟩ := ih₂ fun _ hx => hr ⟨ham.trans hx.1, hx.2⟩
    refine ⟨max d (max n₁ n₂), ?_⟩
    intro u hu hsub
    rcases grid_avoids u (hd.raise (by omega)) with h'|h'
    · exact h₁ u (by omega) fun _ hx => ⟨(hsub hx).1, hx.2.trans h'⟩
    · exact h₂ u (by omega) fun _ hx => ⟨h'.trans hx.1, (hsub hx).2⟩

/-! ## The unit interval -/

theorem cell_in_unit (u : Word) : cell u ⊆ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  obtain ⟨t,rfl⟩ := cell_surj u hx
  exact (cylinder u t).property

theorem toLine_maps (p : orderPerm) :
    Set.MapsTo (toLine p) (Set.Icc 0 1) (Set.Icc 0 1) := by
  intro x hx
  obtain ⟨z,rfl⟩ := value_onto hx
  rw [toLine_value]
  exact value_bounds _

theorem mem_of_pl {p : orderPerm} (h : PL (toLine p) 0 1) : p.val ∈ Rotations.F := by
  obtain ⟨n,hn⟩ := h.deep (toLine_maps p)
  refine Perfect.mem_iff.mpr ⟨p.property, n, ?_⟩
  intro u hu
  obtain ⟨v,hv⟩ := hn u hu (cell_in_unit u)
  refine ⟨v, fun x => lift_call_on_line p 1 (u := u) (v := v) ?_ x⟩
  intro t
  rw [map_one]
  exact hv t

theorem keeps_of_pl {e : UnitIso} (h : PL (extend e) 0 1) : Keeps e := by
  intro t
  rw [← extend_in]
  exact h.preserves t.property

theorem lift_mem {e : UnitIso} (h : PL (extend e) 0 1) :
    perm (lift_valid (keeps_of_pl h)) ∈ Rotations.F := by
  apply mem_of_pl (p := asPerm (lift_valid (keeps_of_pl h)))
  change PL (extend (toUnit (asPerm (lift_valid (keeps_of_pl h))))) 0 1
  rw [toUnit_asPerm, descend_lift]
  exact h

theorem pl_of_affine {p : orderPerm} {u : Word} (h : Perfect.Affine p.val u) :
    PL (toLine p) (origin u) (origin u + scale u) := by
  obtain ⟨v,hv⟩ := h
  let i := (u.length : ℤ) - v.length
  have hs : (2 : ℝ)^i * scale u = scale v := by
    rw [scale_zpow, scale_zpow, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    unfold i
    ring
  refine .affine i (origin v - 2^i * origin u)
    (dyad.sub_mem (origin_mem v) (dyad.mul_mem (two_pow i) (origin_mem u))) ?_
  intro t ht
  obtain ⟨s,rfl⟩ := cell_surj u ht
  obtain ⟨x,rfl⟩ := project_onto s
  rw [cylinder_project]
  change toLine p (value (put u x)) = 2^i * value (put u x) + (origin v - 2^i * origin u)
  rw [toLine_value, hv, value_put, value_put, ← hs]
  ring

theorem scale_append (u : Word) (b : Bool) : scale (u ++ [b]) = scale u / 2 := by
  simp only [scale, List.length_append, List.length_singleton, pow_succ, mul_inv]
  ring

theorem origin_left (u : Word) : origin (u ++ [false]) = origin u := by
  change value (put (u ++ [false]) low) = _
  rw [put_append, value_put]
  change origin u + scale u * value (cons false low) = _
  norm_num [value_cons]

theorem origin_right (u : Word) : origin (u ++ [true]) = origin u + scale u / 2 := by
  change value (put (u ++ [true]) low) = _
  rw [put_append, value_put]
  change origin u + scale u * value (cons true low) = _
  norm_num [value_cons]
  ring

theorem pl_of_mem {p : orderPerm} (hp : p.val ∈ Rotations.F) : PL (toLine p) 0 1 := by
  obtain ⟨n,hn⟩ := (Perfect.mem_iff.mp hp).2
  have cells (i : ℕ) (u : Word) (hi : n ≤ u.length + i) :
      PL (toLine p) (origin u) (origin u + scale u) := by
    induction i generalizing u with
    | zero => exact pl_of_affine (hn u hi)
    | succ i ih =>
      have l := ih (u ++ [false]) (by simp only [List.length_append, List.length_singleton]; omega)
      have r := ih (u ++ [true]) (by simp only [List.length_append, List.length_singleton]; omega)
      have hm := origin_mem (u ++ [true])
      rw [origin_right] at hm
      rw [origin_left, scale_append] at l
      rw [origin_right, scale_append,
        show origin u + scale u / 2 + scale u / 2 = origin u + scale u by ring] at r
      exact .glue (by linarith [scale_pos u]) (by linarith [scale_pos u]) hm l r
  simpa [origin, put, scale] using cells n [] (by simp)

theorem mem_iff {p : orderPerm} : p.val ∈ Rotations.F ↔ PL (toLine p) 0 1 :=
  ⟨pl_of_mem, mem_of_pl⟩

theorem toLine_global {p : orderPerm} (hp : p.val ∈ Rotations.F) : Global (toLine p) := by
  apply (pl_of_mem hp).extend_fixed zero_le_one dyad.zero_mem dyad.one_mem
  · intro x hx
    rcases hx.eq_or_lt with rfl|hx
    · exact onChart_lo (1 : Line) p
    · exact toLine_out p fun h => hx.not_ge h.1
  · intro x hx
    rcases hx.eq_or_lt with e|hx
    · rw [← e]
      exact onChart_hi (1 : Line) p
    · exact toLine_out p fun h => hx.not_ge h.2

theorem onChart_global (hj : Global j) {p : orderPerm} (hp : p.val ∈ Rotations.F) :
    Global (onChart j p) := (hj.mul (toLine_global hp)).mul hj.inv

theorem j_global : Global Static.j := by
  intro a b
  refine .affine 2 (-2) (dyad.neg_mem (by norm_num)) ?_
  intro x _
  rw [Static.j_apply]
  norm_num
  ring

theorem realF_global (f : Rotations.F) : Global (Static.realF f) :=
  onChart_global j_global (p := Subgroup.inclusion Static.increasing f) f.property

/-! ## Realizing a prescribed action in a chart -/

theorem exists_unit {k : Line} (hs : ∀ x : ℝ, x ∉ Set.Ioo (0 : ℝ) 1 → k x = x) :
    ∃ e : UnitIso, extend e = k := by
  have h₀ : k 0 = 0 := hs _ fun h => lt_irrefl _ h.1
  have h₁ : k 1 = 1 := hs _ fun h => lt_irrefl _ h.2
  let e : UnitIso :=
    { toFun := fun x => ⟨k x, by
        have l := k.monotone x.property.1
        have r := k.monotone x.property.2
        rw [h₀] at l
        rw [h₁] at r
        exact ⟨l, r⟩⟩
      invFun := fun x => ⟨k.symm x, by
        exact ⟨k.le_symm_apply.mpr (h₀.symm ▸ x.property.1),
          k.symm_apply_le.mpr (h₁.symm ▸ x.property.2)⟩⟩
      left_inv := fun x => Subtype.ext (k.symm_apply_apply x)
      right_inv := fun x => Subtype.ext (k.apply_symm_apply x)
      map_rel_iff' := fun {_ _} => k.le_iff_le }
  refine ⟨e, ?_⟩
  apply OrderIso.ext
  funext x
  by_cases hx : x ∈ unitInterval
  · exact extend_in e ⟨x,hx⟩
  · rw [extend_out e hx, hs _ fun h => hx ⟨h.1.le,h.2.le⟩]

theorem unit_realization {k : Line} (hp : PL k 0 1)
    (hs : ∀ x : ℝ, x ∉ Set.Ioo (0 : ℝ) 1 → k x = x) :
    ∃ p : orderPerm, p.val ∈ Rotations.F ∧ toLine p = k := by
  obtain ⟨e,rfl⟩ := exists_unit hs
  refine ⟨asPerm (lift_valid (keeps_of_pl hp)), lift_mem hp, ?_⟩
  change extend (toUnit (asPerm (lift_valid (keeps_of_pl hp)))) = _
  rw [toUnit_asPerm, descend_lift]

theorem chart_realization (hj : Global j) (hk : PL k (j 0) (j 1))
    (hs : ∀ x : ℝ, x ∉ Set.Ioo (j 0) (j 1) → k x = x) :
    ∃ p : orderPerm, p.val ∈ Rotations.F ∧ onChart j p = k := by
  let q := j⁻¹ * k * j
  have hq : PL q 0 1 := ((hj.inverse (k (j 0)) (k (j 1))).comp hk).comp (hj 0 1)
  have hqs (x : ℝ) (hx : x ∉ Set.Ioo (0 : ℝ) 1) : q x = x := by
    change j.symm (k (j x)) = x
    rw [hs _ fun h => hx ⟨j.lt_iff_lt.mp h.1, j.lt_iff_lt.mp h.2⟩, j.symm_apply_apply]
  obtain ⟨p,hp,he⟩ := unit_realization hq hqs
  refine ⟨p, hp, ?_⟩
  apply OrderIso.ext
  funext x
  rw [onChart_apply, he]
  change j (j.symm (k (j (j.symm x)))) = k x
  rw [j.apply_symm_apply, j.apply_symm_apply]

theorem realF_iff {g : Line} :
    (∃ f : Rotations.F, Static.realF f = g) ↔
      PL g (-2) 2 ∧ (∀ x : ℝ, x ∉ Set.Ioo (-2 : ℝ) 2 → g x = x) := by
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨realF_global f _ _, Static.realF_supp f⟩
  · rintro ⟨h,hs⟩
    obtain ⟨p,hp,he⟩ := chart_realization (k := g) j_global
      (by rw [Static.j_zero, Static.j_one]; exact h)
      (by rw [Static.j_zero, Static.j_one]; exact hs)
    exact ⟨⟨p.val,hp⟩,he⟩

/-- The two depth-two end cylinders avoid the central open interval in the
fixed chart, including their inward-facing boundary points. -/
theorem run_out (b : Bool) (t : unitInterval) :
    Static.j (origin (Perfect.run b 2) + scale (Perfect.run b 2) * (t : ℝ)) ∉
      Set.Ioo (-1 : ℝ) 1 := by
  have h₀ : (0 : ℝ) ≤ t := t.property.1
  have h₁ : (t : ℝ) ≤ 1 := t.property.2
  cases b
  · intro h
    have h' := h.1
    norm_num [Static.j_apply, origin, put, Perfect.run, scale, value_cons] at h'
    linarith
  · intro h
    have h' := h.2
    norm_num [Static.j_apply, origin, put, Perfect.run, scale, value_cons] at h'
    linarith

theorem fixes_run (p : orderPerm)
    (hs : ∀ x : ℝ, x ∉ Set.Ioo (-1 : ℝ) 1 → onChart Static.j p x = x) (b : Bool) :
    Perfect.Fixes p.val b 2 := by
  intro x
  refine lift_call_on_line p 1 (u := Perfect.run b 2) (v := Perfect.run b 2) ?_ x
  intro t
  rw [map_one]
  have h := hs _ (run_out b t)
  rw [onChart_apply, OrderIso.symm_apply_apply] at h
  exact Static.j.injective h

theorem mem_H {g : Line} (hg : Global g)
    (hs : ∀ x : ℝ, x ∉ Set.Ioo (-1 : ℝ) 1 → g x = x) : g ∈ Static.H := by
  have hs' : ∀ x : ℝ, x ∉ Set.Ioo (Static.j 0) (Static.j 1) → g x = x := by
    rw [Static.j_zero, Static.j_one]
    intro x hx
    exact hs _ fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩
  obtain ⟨p,hp,rfl⟩ := chart_realization j_global (hg _ _) hs'
  have he : p.val ∈ Perfect.E := ⟨hp, fun b => ⟨2, fixes_run p hs b⟩⟩
  exact Static.mem_H _ he

#print axioms PL.deep
#print axioms mem_iff
#print axioms lift_mem
#print axioms chart_realization
#print axioms realF_global
#print axioms realF_iff
#print axioms mem_H

end

end K2179.DyadicPL
