import K2179.Insertion
import K2179.Charts

/-!
# Binary addresses and maps of the closed real unit interval

The binary projection below is Mathlib's `Real.fromBinary`. In particular it is
continuous and surjective, and keeps both addresses of interior dyadic cuts.
-/

namespace K2179.Split

open K2179.Insert K2179.Charts

noncomputable section

abbrev project : X → unitInterval := Real.fromBinary
def value (x : X) : ℝ := project x

theorem project_onto : Function.Surjective project := Real.fromBinary_surjective
theorem project_continuous : Continuous project := Real.fromBinary_continuous

theorem value_bounds (x : X) : 0 ≤ value x ∧ value x ≤ 1 := (project x).property

theorem value_onto {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∃ x, value x = t := by
  obtain ⟨x, hx⟩ := project_onto ⟨t, ht⟩
  exact ⟨x, congrArg (fun z : unitInterval => (z : ℝ)) hx⟩

theorem project_eq {x y : X} : project x = project y ↔ value x = value y :=
  Subtype.ext_iff

theorem value_cons (a : Bool) (x : X) :
    value (cons a x) = ((if a then 1 else 0) + value x) / 2 := by
  let d (z : X) := fun n => finTwoEquiv.symm (z n)
  change Real.ofDigits (d (cons a x)) = ((if a then 1 else 0) + Real.ofDigits (d x)) / 2
  rw [Real.ofDigits_eq_sum_add_ofDigits (d (cons a x)) 1]
  have ht : (fun i => d (cons a x) (i + 1)) = d x := rfl
  rw [ht, Finset.range_one, Finset.sum_singleton, Real.ofDigitsTerm]
  have hd : d (cons a x) 0 = (if a then 1 else 0 : Fin 2) := by cases a <;> rfl
  rw [hd]
  cases a <;> norm_num <;> ring

def low : X := fun _ => false
def high : X := fun _ => true

@[simp] theorem value_low : value low = 0 := by
  have e : cons false low = low := eta low
  have h := value_cons false low
  rw [e] at h
  norm_num at h
  linarith

@[simp] theorem value_high : value high = 1 := by
  have e : cons true high = high := eta high
  have h := value_cons true high
  rw [e] at h
  norm_num at h
  linarith

def origin (u : Word) : ℝ := value (put u low)
def scale (u : Word) : ℝ := ((2 : ℝ) ^ u.length)⁻¹

theorem scale_pos (u : Word) : 0 < scale u := by unfold scale; positivity

theorem value_put (u : Word) (x : X) : value (put u x) = origin u + scale u * value x := by
  induction u with
  | nil => simp [put, origin, scale]
  | cons a u ih =>
    have s : scale (a :: u) = scale u / 2 := by
      simp only [scale, List.length_cons, pow_succ, mul_inv]
      ring
    have e : origin (a :: u) = ((if a then 1 else 0) + origin u) / 2 :=
      value_cons a (put u low)
    rw [put, value_cons, ih, s, e]
    ring

theorem value_put_eq (u : Word) {x y : X} :
    value (put u x) = value (put u y) ↔ value x = value y := by
  rw [value_put, value_put, add_right_inj, mul_right_inj' (scale_pos u).ne']

theorem value_put_lt (u : Word) {x y : X} :
    value (put u x) < value (put u y) ↔ value x < value y := by
  rw [value_put, value_put, add_lt_add_iff_left, mul_lt_mul_iff_of_pos_left (scale_pos u)]

theorem value_put_le (u : Word) {x y : X} :
    value (put u x) ≤ value (put u y) ↔ value x ≤ value y := by
  rw [← not_lt, ← not_lt (a := value y), value_put_lt]

theorem scale_mem (u : Word) : scale u ∈ dyad := by
  have h := two_pow (-(u.length : ℤ))
  rwa [zpow_neg, zpow_natCast] at h

theorem origin_mem (u : Word) : origin u ∈ dyad := by
  induction u with
  | nil => simp [origin, put]
  | cons a u ih =>
    have h : (2 : ℝ)⁻¹ ∈ dyad := by simpa using two_pow (-1)
    have e : origin (a :: u) = ((if a then 1 else 0) + origin u) / 2 :=
      value_cons a (put u low)
    rw [e, div_eq_mul_inv]
    exact dyad.mul_mem (dyad.add_mem (by cases a <;> simp) ih) h

theorem value_put_mem (u : Word) (x : X) : value (put u x) ∈ dyad ↔ value x ∈ dyad := by
  rw [value_put]
  constructor
  · intro h
    have h' := dyad.sub_mem h (origin_mem u)
    rw [add_sub_cancel_left] at h'
    have hm := dyad.mul_mem (two_pow (u.length : ℤ)) h'
    rw [zpow_natCast, scale, mul_inv_cancel_left₀ (by positivity)] at hm
    exact hm
  · exact fun h => dyad.add_mem (origin_mem u) (dyad.mul_mem (scale_mem u) h)

/-! ## First disagreements and fibers of the binary projection -/

variable {x y z : X}

theorem earlier_total (h : x ≠ y) : Earlier x y ∨ Earlier y x := by
  classical
  have hd := Function.ne_iff.mp h
  let i := Nat.find hd
  have hi : x i ≠ y i := Nat.find_spec hd
  have eq : Agree i x y := fun j hj => not_not.mp (Nat.find_min hd hj)
  cases a : x i <;> cases b : y i
  · exact (hi (a.trans b.symm)).elim
  · exact Or.inl ⟨i, eq, a, b⟩
  · exact Or.inr ⟨i, eq.symm, b, a⟩
  · exact (hi (a.trans b.symm)).elim

theorem earlier_asymm (h : Earlier x y) (k : Earlier y x) : False := by
  obtain ⟨i, hi, xi, yi⟩ := h
  obtain ⟨j, hj, yj, xj⟩ := k
  rcases lt_trichotomy i j with lt | eq | gt
  · have he := hj i lt
    rw [yi, xi] at he
    contradiction
  · subst j
    rw [xi] at xj
    contradiction
  · have he := hi j gt
    rw [xj, yj] at he
    contradiction

theorem first_difference (h : Earlier x y) :
    ∃ u s t, x = put u (cons false s) ∧ y = put u (cons true t) := by
  obtain ⟨i, hi, hx, hy⟩ := h
  induction i generalizing x y with
  | zero =>
    refine ⟨[], tail x, tail y, ?_, ?_⟩
    · rw [put, ← hx, eta]
    · rw [put, ← hy, eta]
  | succ i ih =>
    have eq : Agree i (tail x) (tail y) :=
      fun j hj => hi (j + 1) (Nat.succ_lt_succ hj)
    obtain ⟨u, s, t, he, hk⟩ := ih eq hx hy
    refine ⟨x 0 :: u, s, t, ?_, ?_⟩
    · rw [put, ← he, eta]
    · rw [put, ← hk, hi 0 (Nat.zero_lt_succ _), eta]

theorem earlier_bounds (h : Earlier x y) :
    value x ≤ value y ∧ value x < 1 ∧ 0 < value y := by
  obtain ⟨u, s, t, rfl, rfl⟩ := first_difference h
  refine ⟨(value_put_le u).mpr ?_, ?_, ?_⟩
  · simp only [value_cons, Bool.false_eq_true, ↓reduceIte]
    linarith [(value_bounds s).2, (value_bounds t).1]
  · apply lt_of_lt_of_le _ (value_bounds (put u high)).2
    apply (value_put_lt u).mpr
    simp only [value_cons, value_high, Bool.false_eq_true, ↓reduceIte]
    linarith [(value_bounds s).2]
  · apply lt_of_le_of_lt (value_bounds (put u low)).1
    apply (value_put_lt u).mpr
    simp only [value_cons, value_low, ↓reduceIte]
    linarith [(value_bounds t).1]

theorem earlier_of_lt (h : value x < value y) : Earlier x y := by
  have ne : x ≠ y := fun e => h.ne (congrArg value e)
  exact (earlier_total ne).resolve_right (fun he => h.not_ge (earlier_bounds he).1)

theorem eq_low (h : value x = 0) : x = low := by
  by_contra hn
  rcases earlier_total hn with he | he
  · linarith [(earlier_bounds he).2.2, value_low]
  · linarith [(earlier_bounds he).2.2]

theorem eq_high (h : value x = 1) : x = high := by
  by_contra hn
  rcases earlier_total hn with he | he
  · linarith [(earlier_bounds he).2.1]
  · linarith [(earlier_bounds he).2.1, value_high]

theorem fiber_pair (h : Earlier x y) (e : value x = value y) :
    ∃ u, x = put u (cons false high) ∧ y = put u (cons true low) := by
  obtain ⟨u, s, t, rfl, rfl⟩ := first_difference h
  have v := (value_put_eq u).mp e
  simp only [value_cons, Bool.false_eq_true, ↓reduceIte] at v
  have es : s = high := eq_high (by linarith [(value_bounds s).2, (value_bounds t).1])
  have et : t = low := eq_low (by linarith [(value_bounds s).2, (value_bounds t).1])
  exact ⟨u, by rw [es], by rw [et]⟩

theorem no_middle (h : Earlier x y) (e : value x = value y)
    (hx : Earlier x z) (hy : Earlier z y) : False := by
  obtain ⟨u, rfl, rfl⟩ := fiber_pair h e
  by_cases hz : ∃ t, z = put u t
  · obtain ⟨t, rfl⟩ := hz
    rw [earlier_put] at hx hy
    have ex := (earlier_cons false (t 0) high (tail t)).mp (by rwa [eta])
    have ey := (earlier_cons (t 0) true (tail t) low).mp (by rwa [eta])
    have nh : ¬ Earlier high (tail t) := fun he => by
      linarith [value_high, (earlier_bounds he).2.1]
    have nl : ¬ Earlier (tail t) low := fun he => by
      linarith [value_low, (earlier_bounds he).2.2]
    cases h0 : t 0 <;> simp [h0, nh, nl] at ex ey
  · exact earlier_asymm ((earlier_replace hz (cons true low)).1.mp hx) hy

theorem earlier_trans (h : Earlier x y) (k : Earlier y z) : Earlier x z := by
  obtain ⟨i, hi, xi, yi⟩ := h
  obtain ⟨j, hj, yj, zj⟩ := k
  rcases lt_trichotomy i j with lt | eq | gt
  · exact ⟨i, fun n hn => (hi n hn).trans (hj n (hn.trans lt)), xi,
      (hj i lt).symm.trans yi⟩
  · subst j
    rw [yi] at yj
    contradiction
  · exact ⟨j, fun n hn => (hi n (hn.trans gt)).trans (hj n hn), (hi j gt).trans yj, zj⟩

/-! ## Descent and the group laws -/

variable {f g : Pair}

theorem preserves_fiber (hf : Valid f) (b : Bool) (e : value x = value y) :
    value (f b x) = value (f b y) := by
  have aux : ∀ s t : X, value s = value t → ¬ value (f b s) < value (f b t) := by
    intro s t hs ht
    obtain ⟨r, hsr, hrt⟩ := exists_between ht
    obtain ⟨z, rfl⟩ := value_onto
      (show r ∈ Set.Icc (0 : ℝ) 1 from
        ⟨(value_bounds _).1.trans hsr.le, hrt.le.trans (value_bounds _).2⟩)
    have h₁ := hf.inc (!b) _ _ (earlier_of_lt hsr)
    have h₂ := hf.inc (!b) _ _ (earlier_of_lt hrt)
    rw [hf.undo b] at h₁ h₂
    exact no_middle (earlier_trans h₁ h₂) hs h₁ h₂
  exact le_antisymm (le_of_not_gt (aux y x e.symm)) (le_of_not_gt (aux x y e))

def address (t : unitInterval) : X := Classical.choose (project_onto t)

@[simp] theorem project_address (t : unitInterval) : project (address t) = t :=
  Classical.choose_spec (project_onto t)

def act (f : Pair) (b : Bool) (t : unitInterval) : unitInterval :=
  project (f b (address t))

theorem act_project (hf : Valid f) (b : Bool) (x : X) :
    act f b (project x) = project (f b x) :=
  project_eq.mpr (preserves_fiber hf b (project_eq.mp (project_address (project x))))

theorem act_undo (hf : Valid f) (b : Bool) (t : unitInterval) :
    act f (!b) (act f b t) = t := by
  obtain ⟨x, rfl⟩ := project_onto t
  rw [act_project hf, act_project hf, hf.undo b]

theorem act_mono (hf : Valid f) (b : Bool) : Monotone (act f b) := by
  intro s t hst
  obtain ⟨x, rfl⟩ := project_onto s
  obtain ⟨y, rfl⟩ := project_onto t
  rcases hst.eq_or_lt with e | h
  · rw [e]
  rw [act_project hf, act_project hf]
  exact (earlier_bounds (hf.inc b _ _ (earlier_of_lt (show value x < value y from h)))).1

/-- An increasing binary bijection descends to an increasing real bijection. -/
def descend (hf : Valid f) : unitInterval ≃o unitInterval where
  toFun := act f false
  invFun := act f true
  left_inv := act_undo hf false
  right_inv := act_undo hf true
  map_rel_iff' := by
    intro x y
    change act f false x ≤ act f false y ↔ x ≤ y
    refine ⟨fun h => ?_, fun h => act_mono hf false h⟩
    have he := act_mono hf (!false) h
    rwa [act_undo hf, act_undo hf] at he

@[simp] theorem descend_project (hf : Valid f) (x : X) :
    descend hf (project x) = project (f false x) := act_project hf false x

@[simp] theorem descend_symm_project (hf : Valid f) (x : X) :
    (descend hf).symm (project x) = project (f true x) := act_project hf true x

@[simp] theorem descend_blank : descend blank_valid = 1 := by
  apply OrderIso.ext
  funext t
  obtain ⟨x, rfl⟩ := project_onto t
  rw [descend_project]
  rfl

theorem descend_compose (hg : Valid g) (hf : Valid f) :
    descend (hg.compose hf) = descend hg * descend hf := by
  apply OrderIso.ext
  funext t
  obtain ⟨x, rfl⟩ := project_onto t
  change descend (hg.compose hf) (project x) = descend hg (descend hf (project x))
  rw [descend_project, descend_project, descend_project]
  rfl

theorem descend_flip (hf : Valid f) :
    descend (hf.flip true) = (descend hf)⁻¹ := by
  apply OrderIso.ext
  funext t
  rfl

theorem descend_injective (hf : Valid f) (hg : Valid g)
    (he : descend hf = descend hg) : f = g := by
  have same : ∀ b x, value (f b x) = value (g b x) := by
    intro b x
    apply project_eq.mp
    cases b
    · rw [← descend_project hf, ← descend_project hg, he]
    · rw [← descend_symm_project hf, ← descend_symm_project hg, he]
  have aux : ∀ {p q : Pair}, Valid p → Valid q → ∀ b,
      (∀ x, value (p b x) = value (q b x)) → ∀ x, ¬ Earlier (p b x) (q b x) := by
    intro p q hp hq b e x h
    let z := q (!b) (p b x)
    have hz : Earlier z x := by
      have hh := hq.inc (!b) _ _ h
      rwa [hq.undo b] at hh
    have qz : q b z = p b x := by
      simpa only [Bool.not_not] using hq.undo (!b) (p b x)
    have hl := hp.inc b _ _ hz
    have hv := (e z).trans ((congrArg value qz).trans (e x))
    exact no_middle (earlier_trans hl h) hv hl h
  funext b x
  by_contra hn
  exact (earlier_total hn).elim (aux hf hg b (same b) x)
    (aux hg hf b (fun y => (same b y).symm) x)

/-! ## The dyadic subring and the two addresses of an interior dyadic -/

theorem denominator {r : ℝ} (h : r ∈ dyad) :
    ∃ (n : ℕ) (z : ℤ), (2 : ℝ) ^ n * r = z := by
  unfold dyad at h
  induction h using Subring.closure_induction with
  | mem r hr =>
    obtain ⟨k, rfl⟩ := hr
    cases k with
    | ofNat n => exact ⟨0, (2 : ℤ) ^ n, by simp⟩
    | negSucc n =>
      refine ⟨n + 1, 1, ?_⟩
      change (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (Int.negSucc n) = ((1 : ℤ) : ℝ)
      rw [zpow_negSucc, mul_inv_cancel₀ (by positivity), Int.cast_one]
  | zero => exact ⟨0, 0, by simp⟩
  | one => exact ⟨0, 1, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨n, z, hz⟩ := ha
    obtain ⟨m, w, hw⟩ := hb
    refine ⟨n + m, 2 ^ m * z + 2 ^ n * w, ?_⟩
    push_cast
    rw [pow_add, ← hz, ← hw]
    ring
  | neg a _ ha =>
    obtain ⟨n, z, hz⟩ := ha
    exact ⟨n, -z, by rw [mul_neg, hz, Int.cast_neg]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨n, z, hz⟩ := ha
    obtain ⟨m, w, hw⟩ := hb
    refine ⟨n + m, z * w, ?_⟩
    rw [pow_add, Int.cast_mul, ← hz, ← hw]
    ring

def Boundary (x : X) : Prop :=
  x = low ∨ x = high ∨ ∃ y, x ≠ y ∧ value x = value y

theorem boundary_cons (a : Bool) (h : Boundary x) : Boundary (cons a x) := by
  rcases h with h | h | ⟨y, hn, he⟩
  · subst x
    cases a
    · exact Or.inl (eta low)
    · refine Or.inr (Or.inr ⟨cons false high, ?_, ?_⟩)
      · intro e
        have he : true = false := congrFun e 0
        contradiction
      · norm_num [value_cons]
  · subst x
    cases a
    · refine Or.inr (Or.inr ⟨cons true low, ?_, ?_⟩)
      · intro e
        have he : false = true := congrFun e 0
        contradiction
      · norm_num [value_cons]
    · exact Or.inr (Or.inl (eta high))
  · refine Or.inr (Or.inr ⟨cons a y, ?_, ?_⟩)
    · intro e
      exact hn (funext fun i => congrFun e (i + 1))
    · rw [value_cons, value_cons, he]

theorem boundary_of_denominator (n : ℕ) (z : ℤ) (h : (2 : ℝ) ^ n * value x = z) :
    Boundary x := by
  induction n generalizing z x with
  | zero =>
    rw [pow_zero, one_mul] at h
    have v := value_bounds x
    have l : (0 : ℝ) ≤ z := h ▸ v.1
    have r : (z : ℝ) ≤ 1 := h ▸ v.2
    have zl : 0 ≤ z := by exact_mod_cast l
    have zr : z ≤ 1 := by exact_mod_cast r
    rcases show z = 0 ∨ z = 1 by omega with hz | hz
    · exact Or.inl (eq_low (by simpa [hz] using h))
    · exact Or.inr (Or.inl (eq_high (by simpa [hz] using h)))
  | succ n ih =>
    have head := value_cons (x 0) (tail x)
    rw [eta] at head
    rw [head, pow_succ] at h
    have ht : Boundary (tail x) := by
      cases e : x 0
      · apply ih z
        simp only [e, Bool.false_eq_true, ↓reduceIte] at h
        linarith
      · apply ih (z - 2 ^ n)
        simp only [e, ↓reduceIte] at h
        push_cast
        linarith
    simpa only [eta] using boundary_cons (x 0) ht

theorem pair_dyadic (h : Earlier x y) (e : value x = value y) : value x ∈ dyad := by
  obtain ⟨u, rfl, _⟩ := fiber_pair h e
  apply (value_put_mem u _).mpr
  rw [value_cons, value_high]
  convert two_pow (-1) using 1
  norm_num

theorem dyadic_iff (x : X) : value x ∈ dyad ↔ Boundary x := by
  constructor
  · intro hd
    obtain ⟨n, z, hz⟩ := denominator hd
    exact boundary_of_denominator n z hz
  · rintro (rfl | rfl | ⟨y, hn, he⟩)
    · simp
    · simp
    rcases earlier_total hn with h | h
    · exact pair_dyadic h he
    · rw [he]
      exact pair_dyadic h he.symm

theorem low_fixed (hf : Valid f) (b : Bool) : f b low = low := by
  by_contra hn
  rcases earlier_total hn with h | h
  · linarith [(earlier_bounds h).2.2, value_low]
  · have h' := hf.inc (!b) _ _ h
    rw [hf.undo b] at h'
    linarith [(earlier_bounds h').2.2, value_low]

theorem high_fixed (hf : Valid f) (b : Bool) : f b high = high := by
  by_contra hn
  rcases earlier_total hn with h | h
  · have h' := hf.inc (!b) _ _ h
    rw [hf.undo b] at h'
    linarith [(earlier_bounds h').2.1, value_high]
  · linarith [(earlier_bounds h).2.1, value_high]

theorem boundary_map (hf : Valid f) (b : Bool) (hx : Boundary x) : Boundary (f b x) := by
  rcases hx with rfl | rfl | ⟨y, hn, he⟩
  · exact Or.inl (low_fixed hf b)
  · exact Or.inr (Or.inl (high_fixed hf b))
  refine Or.inr (Or.inr ⟨f b y, ?_, preserves_fiber hf b he⟩)
  intro e
  apply hn
  exact (hf.undo b x).symm.trans ((congrArg (f (!b)) e).trans (hf.undo b y))

theorem value_preserves (hf : Valid f) (b : Bool) (x : X) :
    value (f b x) ∈ dyad ↔ value x ∈ dyad := by
  rw [dyadic_iff, dyadic_iff]
  refine ⟨fun h => ?_, boundary_map hf b⟩
  simpa only [hf.undo b] using boundary_map hf (!b) h

theorem descend_preserves (hf : Valid f) (t : unitInterval) :
    (descend hf t : ℝ) ∈ dyad ↔ (t : ℝ) ∈ dyad := by
  obtain ⟨x, rfl⟩ := project_onto t
  rw [descend_project]
  exact value_preserves hf false x

/-! ## Prefix charts -/

/-- The affine map onto the real binary subinterval belonging to a word. -/
def cylinder (u : Word) (t : unitInterval) : unitInterval :=
  project (put u (address t))

@[simp] theorem cylinder_project (u : Word) (x : X) :
    cylinder u (project x) = project (put u x) :=
  project_eq.mpr ((value_put_eq u).mpr (project_eq.mp (project_address (project x))))

theorem cylinder_affine (u : Word) (t : unitInterval) :
    (cylinder u t : ℝ) = origin u + scale u * (t : ℝ) := by
  obtain ⟨x, rfl⟩ := project_onto t
  rw [cylinder_project]
  exact value_put u x

theorem cylinder_strict (u : Word) : StrictMono (cylinder u) := by
  intro s t h
  obtain ⟨x, rfl⟩ := project_onto s
  obtain ⟨y, rfl⟩ := project_onto t
  rw [cylinder_project, cylinder_project]
  exact (value_put_lt u).mpr h

theorem cylinder_preserves (u : Word) (t : unitInterval) :
    (cylinder u t : ℝ) ∈ dyad ↔ (t : ℝ) ∈ dyad := by
  obtain ⟨x, rfl⟩ := project_onto t
  rw [cylinder_project]
  exact value_put_mem u x

theorem cylinder_append (u v : Word) (t : unitInterval) :
    cylinder (u ++ v) t = cylinder u (cylinder v t) := by
  obtain ⟨x, rfl⟩ := project_onto t
  rw [cylinder_project, cylinder_project, cylinder_project, put_append]

def cell (u : Word) : Set ℝ := Set.Icc (origin u) (origin u + scale u)

theorem cell_mem (u : Word) (t : unitInterval) : (cylinder u t : ℝ) ∈ cell u := by
  rw [cylinder_affine]
  have hp := (scale_pos u).le
  exact ⟨le_add_of_nonneg_right (mul_nonneg hp t.property.1),
    by linarith [mul_le_of_le_one_right hp t.property.2]⟩

theorem cell_surj (u : Word) {t : ℝ} (ht : t ∈ cell u) :
    ∃ s : unitInterval, (cylinder u s : ℝ) = t := by
  let s : unitInterval := ⟨(t - origin u) / scale u, div_nonneg (sub_nonneg.mpr ht.1)
    (scale_pos u).le, (div_le_one (scale_pos u)).mpr (by linarith [ht.2])⟩
  refine ⟨s, ?_⟩
  rw [cylinder_affine]
  change origin u + scale u * ((t - origin u) / scale u) = t
  rw [mul_div_cancel₀ _ (scale_pos u).ne', add_sub_cancel]

def intervalChart (u : Word) : unitInterval ≃o cell u :=
  StrictMono.orderIsoOfSurjective (fun t => ⟨(cylinder u t : ℝ), cell_mem u t⟩)
    (fun _ _ h => cylinder_strict u h) (by
      intro y
      obtain ⟨t, ht⟩ := cell_surj u y.property
      exact ⟨t, Subtype.ext ht⟩)

theorem intervalChart_project (u : Word) (x : X) :
    (intervalChart u (project x) : ℝ) = value (put u x) := by
  change (cylinder u (project x) : ℝ) = _
  rw [cylinder_project]
  rfl

theorem intervalChart_preserves (u : Word) (t : unitInterval) :
    (intervalChart u t : ℝ) ∈ dyad ↔ (t : ℝ) ∈ dyad := cylinder_preserves u t

/-- A prefix call gives a real chart identity, including both endpoints. -/
theorem descend_call (hf : Valid f) (hg : Valid g) {u v : Word}
    (h : ∀ x, f false (put u x) = put v (g false x)) (t : unitInterval) :
    descend hf (cylinder u t) = cylinder v (descend hg t) := by
  obtain ⟨x, rfl⟩ := project_onto t
  rw [cylinder_project, descend_project, h, descend_project, cylinder_project]

theorem descend_pack {ι : Type*} {d : ι → Word} {F : ι → Pair} (hd : Sep d)
    (hF : ∀ i, Valid (F i)) (i : ι) (t : unitInterval) :
    descend (pack_valid hd hF) (cylinder (d i) t) = cylinder (d i) (descend (hF i) t) :=
  descend_call _ _ (pack_in hd F false i) t

#print axioms descend_compose
#print axioms descend_injective
#print axioms descend_preserves
#print axioms intervalChart_preserves
#print axioms descend_pack

end

end K2179.Split
