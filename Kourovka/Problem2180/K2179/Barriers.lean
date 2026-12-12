import Mathlib

/-!
# Fixed points and insulation on the line

Words use right-to-left composition. A suffix after an integral number of complete
iterations represents an actual intermediate position. This includes reverse traces by
`reverse_state`. The parameters do not have to obey any periodicity or locality rule.
Locality is a hypothesis on which parameter a letter can use at a given site.
-/

namespace K2179.Barriers

open Set

noncomputable section

abbrev Line := ℝ ≃o ℝ

variable {α ι P : Type*} {F G : α → Line} {w : List α}
variable {L R H M D : ℝ} {x : ℝ} {S : Set ℝ}

/-- Letters are signed when required. -/
def eval (F : α → Line) (w : List α) : Line := (w.map F).prod

theorem eval_nil (F : α → Line) (x : ℝ) : eval F [] x = x := rfl

theorem eval_cons (F : α → Line) (a : α) (w : List α) (x : ℝ) :
    eval F (a :: w) x = F a (eval F w x) := rfl

theorem eval_append (F : α → Line) (p q : List α) :
    eval F (p ++ q) = eval F p * eval F q := by
  simp only [eval, List.map_append, List.prod_append]

/-- All positions, including the initial and final points of one traversal. -/
def Inside (F : α → Line) (w : List α) (x : ℝ) (S : Set ℝ) : Prop :=
  ∀ p q : List α, p ++ q = w → eval F q x ∈ S

theorem Inside.start (h : Inside F w x S) : x ∈ S := by
  simpa only [eval_nil] using h w [] (List.append_nil _)

theorem Inside.tail {a : α} (h : Inside F (a :: w) x S) : Inside F w x S := by
  intro p q hpq
  exact h (a :: p) q (by rw [List.cons_append, hpq])

theorem Inside.finish (h : Inside F w x S) : eval F w x ∈ S :=
  h [] w (List.nil_append _)

/-- Equality is only needed for letters in the word. -/
def Matches (F G : α → Line) (w : List α) (S : Set ℝ) : Prop :=
  ∀ a ∈ w, ∀ y ∈ S, F a y = G a y

theorem Inside.transfer (h : Inside F w x S) (e : Matches F G w S) :
    eval F w x = eval G w x := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    rw [eval_cons, eval_cons, e a (List.mem_cons_self ..) _ h.tail.finish]
    exact congrArg (G a) (ih h.tail (fun b hb => e b (List.mem_cons_of_mem a hb)))

theorem Inside.transfer_suffix (h : Inside F w x S) (e : Matches F G w S)
    (p q : List α) (hpq : p ++ q = w) : eval F q x = eval G q x := by
  subst w
  have hq : Inside F q x S := by
    intro r s hrs
    exact h (p ++ r) s (by rw [List.append_assoc, hrs])
  exact hq.transfer (fun a ha => e a (List.mem_append.mpr (Or.inr ha)))

/-- A bound on every intermediate position, from any start, in one word. -/
def Budget (F : α → Line) (w : List α) (L : ℝ) : Prop :=
  ∀ (x : ℝ) (p q : List α), p ++ q = w → |eval F q x - x| ≤ L

theorem eval_displacement (h : ∀ a ∈ w, ∀ y, |F a y - y| ≤ R) (x : ℝ) :
    |eval F w x - x| ≤ w.length * R := by
  induction w with
  | nil => simp [eval_nil]
  | cons a t ih =>
    rw [eval_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ |F a (eval F t x) - eval F t x| + |eval F t x - x| := abs_sub_le _ _ _
      _ ≤ R + t.length * R := add_le_add (h a (List.mem_cons_self ..) _)
        (ih fun b hb => h b (List.mem_cons_of_mem a hb))
      _ = _ := by ring

theorem budget_of_letters (hR : 0 ≤ R) (h : ∀ a ∈ w, ∀ y, |F a y - y| ≤ R)
    (hL : w.length * R ≤ L) : Budget F w L := by
  intro x p q hpq
  subst w
  apply (eval_displacement (w := q) (fun a ha => h a (List.mem_append.mpr (Or.inr ha))) x).trans
  apply le_trans _ hL
  rw [List.length_append, Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) hR

/-- Each interval has opposite baseline moves with all their intermediate positions inside. -/
def Witnesses (F : α → Line) (w : List α) (H : ℝ) : Prop :=
  ∀ a : ℝ, ∃ x y, Inside F w x (Icc a (a + H)) ∧ Inside F w y (Icc a (a + H)) ∧
    eval F w x < x ∧ y < eval F w y

theorem witnesses_of_recurring_moves (h : Budget F w L)
    (hR : ∀ a : ℝ, ∃ x ∈ Icc a (a + R), ∃ y ∈ Icc a (a + R),
      eval F w x < x ∧ y < eval F w y)
    (hH : R + 2 * L ≤ H) : Witnesses F w H := by
  intro a
  obtain ⟨x, hx, y, hy, h₁, h₂⟩ := hR (a + L)
  have margin : ∀ z ∈ Icc (a + L) (a + L + R), Inside F w z (Icc a (a + H)) := by
    intro z hz p q hpq
    obtain ⟨hl, hu⟩ := abs_le.mp (h z p q hpq)
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  exact ⟨x, y, margin x hx, margin y hy, h₁, h₂⟩

/-- Only the baseline is assumed to have recurring witnesses. -/
theorem Witnesses.fixed (h : Witnesses F w H) (a : ℝ)
    (e : Matches F G w (Icc a (a + H))) :
    ∃ z ∈ Icc a (a + H), eval G w z = z := by
  obtain ⟨x, y, hx, hy, h₁, h₂⟩ := h a
  rw [hx.transfer e] at h₁
  rw [hy.transfer e] at h₂
  exact isPreconnected_Icc.intermediate_value₂ hx.start hy.start
    (eval G w).continuous.continuousOn continuousOn_id h₁.le h₂.le

/-- A closed interval in which a parameter may vary. -/
structure Tile where
  lo : ℝ
  hi : ℝ
  ordered : lo ≤ hi

def Tile.carrier (t : Tile) : Set ℝ := Icc t.lo t.hi

def Near (t : Tile) (D x : ℝ) : Prop := ∃ z ∈ t.carrier, |z - x| ≤ D

def Spaced (T : ι → Tile) (d : ℝ) : Prop :=
  ∀ i j, i ≠ j → (T i).hi + d < (T j).lo ∨ (T j).hi + d < (T i).lo

variable {T : ι → Tile}

theorem Spaced.weaken (h : Spaced T D) (e : R ≤ D) : Spaced T R := by
  intro i j hij
  rcases h i j hij with h' | h'
  · left
    linarith
  · right
    linarith

theorem Spaced.unique (h : Spaced T (2 * D)) {i j : ι}
    (hi : Near (T i) D x) (hj : Near (T j) D x) : i = j := by
  obtain ⟨u, hu, hu'⟩ := hi
  obtain ⟨v, hv, hv'⟩ := hj
  obtain ⟨ul, uu⟩ := abs_le.mp hu'
  obtain ⟨vl, vu⟩ := abs_le.mp hv'
  by_contra hij
  rcases h i j hij with h' | h'
  · linarith [hu.2, hv.1]
  · linarith [hv.2, hu.1]

/-- Every point is trapped between two fixed points with a controlled distance. -/
def Brackets (f : Line) (R : ℝ) : Prop :=
  ∀ x, ∃ a b, a ≤ x ∧ x ≤ b ∧ b - a ≤ R ∧ f a = a ∧ f b = b

/-- If the gap around a point meets a variable tile, place the two witness
intervals immediately beyond that tile, with a strictly positive margin on both
sides. Otherwise place them at the point itself. Closed supports are allowed. -/
theorem brackets_of_sparse_changes (h : Witnesses F w H) (hH : 0 < H)
    (hM : 0 ≤ M) (size : ∀ i, (T i).hi - (T i).lo ≤ M)
    (sep : Spaced T (2 * H))
    (unchanged : ∀ a ∈ w, ∀ y, (∀ i, y ∉ (T i).carrier) → F a y = G a y) :
    Brackets (eval G w) (M + 4 * H) := by
  have fixed : ∀ a : ℝ, (∀ y ∈ Icc a (a + H), ∀ i, y ∉ (T i).carrier) →
      ∃ z ∈ Icc a (a + H), eval G w z = z := by
    intro a ha
    exact h.fixed a (fun b hb y hy => unchanged b hb y (ha y hy))
  intro x
  by_cases hit : ∃ i, Near (T i) H x
  · obtain ⟨i, z, hz, hzx⟩ := hit
    obtain ⟨hl, hu⟩ := abs_le.mp hzx
    obtain ⟨a, ha, fa⟩ := fixed ((T i).lo - 2 * H) (by
      intro y hy j hj
      by_cases hij : i = j
      · subst j
        linarith [hj.1, hy.2]
      rcases sep i j hij with h' | h'
      · linarith [hj.1, hy.2, (T i).ordered]
      · linarith [hj.2, hy.1])
    obtain ⟨b, hb, fb⟩ := fixed ((T i).hi + H) (by
      intro y hy j hj
      by_cases hij : i = j
      · subst j
        linarith [hj.2, hy.1]
      rcases sep i j hij with h' | h'
      · linarith [hj.1, hy.2]
      · linarith [hj.2, hy.1, (T i).ordered])
    exact ⟨a, b, by linarith [ha.2, hz.1], by linarith [hb.1, hz.2],
      by linarith [ha.1, hb.2, size i], fa, fb⟩
  · obtain ⟨a, ha, fa⟩ := fixed (x - H) (by
      intro y hy j hj
      exact hit ⟨j, y, hj, abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩)
    obtain ⟨b, hb, fb⟩ := fixed x (by
      intro y hy j hj
      exact hit ⟨j, y, hj, abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩)
    exact ⟨a, b, by linarith [ha.2], hb.1, by linarith [ha.1, hb.2], fa, fb⟩

theorem power_step (f : Line) (k : ℤ) (x : ℝ) :
    (f ^ (k + 1)) x = f ((f ^ k) x) := by
  rw [add_comm k, zpow_add, zpow_one]
  rfl

theorem fixed_power {f : Line} {a : ℝ} (ha : f a = a) (k : ℤ) :
    (f ^ k) a = a := by
  induction k using Int.induction_on with
  | zero => rw [zpow_zero]; rfl
  | succ n ih => rw [power_step, ih, ha]
  | pred n ih =>
    apply f.injective
    rw [← power_step, sub_add_cancel, ih, ha]

theorem Brackets.displacement {f : Line} (b : Brackets f R) (k : ℤ) (x : ℝ) :
    |(f ^ k) x - x| ≤ R := by
  obtain ⟨a, c, hax, hxc, hac, ha, hc⟩ := b x
  have lower := (f ^ k).monotone hax
  have upper := (f ^ k).monotone hxc
  rw [fixed_power ha] at lower
  rw [fixed_power hc] at upper
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A point of a trace, with `q` a suffix of `w`. -/
def state (F : α → Line) (w : List α) (x : ℝ) (k : ℤ) (q : List α) : ℝ :=
  eval F q ((eval F w ^ k) x)

/-- Starting at step `k + 1` and undoing the prefix gives exactly this same position.
In particular no bound on a new set of backward traces is needed. -/
theorem reverse_state (F : α → Line) (x : ℝ) (k : ℤ) (p q : List α) (hpq : p ++ q = w) :
    (eval F p)⁻¹ ((eval F w ^ (k + 1)) x) = state F w x k q := by
  subst w
  rw [power_step, state, eval_append]
  exact (eval F p).symm_apply_apply _

/-- Every suffix at every integral time, including time zero. -/
def TraceIn (F : α → Line) (w : List α) (x : ℝ) (S : Set ℝ) : Prop :=
  ∀ k : ℤ, Inside F w ((eval F w ^ k) x) S

def SameTrace (F G : α → Line) (w : List α) (x : ℝ) : Prop :=
  ∀ (k : ℤ) (p q : List α), p ++ q = w → state F w x k q = state G w x k q

theorem SameTrace.power (h : SameTrace F G w x) (k : ℤ) :
    (eval F w ^ k) x = (eval G w ^ k) x := by
  simpa only [state, eval_nil] using h k w [] (List.append_nil _)

theorem SameTrace.natPower (h : SameTrace F G w x) (n : ℕ) :
    (eval F w ^ n) x = (eval G w ^ n) x := by
  simpa only [zpow_natCast] using h.power n

theorem SameTrace.reverse (h : SameTrace F G w x)
    (k : ℤ) (p q : List α) (hpq : p ++ q = w) :
    (eval F p)⁻¹ ((eval F w ^ (k + 1)) x) = (eval G p)⁻¹ ((eval G w ^ (k + 1)) x) := by
  rw [reverse_state F x k p q hpq, reverse_state G x k p q hpq, h k p q hpq]

theorem TraceIn.transfer (h : TraceIn F w x S) (e : Matches F G w S) :
    SameTrace F G w x := by
  have eq : ∀ k : ℤ, (eval F w ^ k) x = (eval G w ^ k) x := by
    intro k
    induction k using Int.induction_on with
    | zero => rw [zpow_zero, zpow_zero]
    | succ n ih =>
      rw [power_step, power_step, (h _).transfer e, ih]
    | pred n ih =>
      apply (eval G w).injective
      rw [← (h _).transfer e, ← power_step, ← power_step, sub_add_cancel, ih]
  intro k p q hpq
  rw [state, state, (h k).transfer_suffix e p q hpq, eq]

theorem state_bound (b : Brackets (eval F w) R) (h : Budget F w L)
    (x : ℝ) (k : ℤ) (p q : List α) (hpq : p ++ q = w) :
    |state F w x k q - x| ≤ R + L := by
  apply (abs_sub_le _ ((eval F w ^ k) x) _).trans
  rw [add_comm R L]
  exact add_le_add (h _ p q hpq) (b.displacement k x)

theorem trace_in_ball (b : Brackets (eval F w) R) (h : Budget F w L)
    (margin : R + L ≤ D) (x : ℝ) :
    TraceIn F w x {y | |y - x| ≤ D} := by
  intro k p q hpq
  exact (state_bound b h x k p q hpq).trans margin

/-- A letter may depend only on parameters of tiles containing its input. Static
letters are allowed anywhere. The parameters may be assigned independently. -/
def Local (T : ι → Tile) (A : (ι → P) → α → Line) (w : List α) : Prop :=
  ∀ s t : ι → P, ∀ a ∈ w, ∀ x, (∀ i, x ∈ (T i).carrier → s i = t i) → A s a x = A t a x

/-- The geometric data fixed before choosing an exponent. -/
structure Setup (T : ι → Tile) (A : (ι → P) → α → Line) (w : List α)
    (base : ι → P) (M H L D : ℝ) : Prop where
  width : ∀ i, (T i).hi - (T i).lo ≤ M
  nonneg : 0 ≤ M
  window : 0 < H
  cost : 0 ≤ L
  margin : M + 4 * H + L < D
  spaced : Spaced T (2 * D)
  localRule : Local T A w
  movement : ∀ s, Budget (A s) w L
  baseline : Witnesses (A base) w H

variable {A : (ι → P) → α → Line} {base : ι → P}

namespace Setup

variable (u : Setup T A w base M H L D)
include u

theorem radius_pos : 0 < D := by
  linarith [u.nonneg, u.window, u.cost, u.margin]

theorem brackets (s : ι → P) : Brackets (eval (A s) w) (M + 4 * H) := by
  apply brackets_of_sparse_changes u.baseline u.window u.nonneg u.width
    (u.spaced.weaken (by linarith [u.nonneg, u.window, u.cost, u.margin]))
  intro a ha y hy
  exact u.localRule base s a ha y (fun i hi => (hy i hi).elim)

theorem bound (s : ι → P) (x : ℝ) (k : ℤ) (p q : List α) (hpq : p ++ q = w) :
    |state (A s) w x k q - x| < D :=
  (state_bound (u.brackets s) (u.movement s) x k p q hpq).trans_lt u.margin

theorem orbit (s : ι → P) (x : ℝ) (n : ℕ) :
    |(eval (A s) w ^ n) x - x| < D := by
  simpa only [state, eval_nil, zpow_natCast] using u.bound s x n w [] (List.append_nil _)

theorem trace (s : ι → P) (x : ℝ) : TraceIn (A s) w x {y | |y - x| ≤ D} :=
  trace_in_ball (u.brackets s) (u.movement s) u.margin.le x

/-- At most one selected tile can ever be consulted. This holds even for two
different parameter assignments and unrelated positive or negative times. -/
theorem unique_visit {s t : ι → P} {i j : ι} {k l : ℤ} {p q r v : List α}
    (hpq : p ++ q = w) (hrv : r ++ v = w)
    (hi : state (A s) w x k q ∈ (T i).carrier)
    (hj : state (A t) w x l v ∈ (T j).carrier) : i = j :=
  u.spaced.unique (x := x) ⟨_, hi, (u.bound s x k p q hpq).le⟩
    ⟨_, hj, (u.bound t x l r v hrv).le⟩

/-- Even agreement of the other system on this one ball is sufficient. -/
theorem compare (s : ι → P) (e : Matches (A s) G w {y | |y - x| ≤ D}) :
    SameTrace (A s) G w x :=
  (u.trace s x).transfer e

theorem insulate {s t : ι → P} (e : ∀ i, Near (T i) D x → s i = t i) :
    SameTrace (A s) (A t) w x := by
  apply u.compare s
  intro a ha y hy
  exact u.localRule s t a ha y (fun i hi => e i ⟨y, hi, hy⟩)

/-- On the entire neighborhood of the storage tile, changing the controller
or any other parameter cannot affect even one intermediate site. -/
theorem near {i : ι} {s t : ι → P} (hx : Near (T i) D x) (e : s i = t i) :
    SameTrace (A s) (A t) w x := by
  apply u.insulate
  intro j hj
  rw [u.spaced.unique hj hx]
  exact e

/-- Outside its neighborhood, changing the storage parameter alone is invisible. -/
theorem away {i : ι} {s t : ι → P} (hx : ¬ Near (T i) D x)
    (e : ∀ j, j ≠ i → s j = t j) : SameTrace (A s) (A t) w x := by
  apply u.insulate
  intro j hj
  exact e j (fun hji => hx (hji ▸ hj))

theorem at_cut {c : ℝ} (far : ∀ i, ∀ y ∈ (T i).carrier, 2 * D < |y - c|)
    (hx : |x - c| ≤ D) (s t : ι → P) : SameTrace (A s) (A t) w x := by
  apply u.insulate
  rintro i ⟨y, hy, hyx⟩
  have h := (abs_sub_le y x c).trans (add_le_add hyx hx)
  exfalso
  linarith [far i y hy]

/-- The inner interval of a cut maps strictly inside the interpolation window.
We give the stronger estimate of twice the radius. -/
theorem cut_image {c : ℝ} (hx : |x - c| ≤ D) (s : ι → P) (n : ℕ) :
    |(eval (A s) w ^ n) x - c| < 2 * D := by
  apply (abs_sub_le _ x _).trans_lt
  linarith [u.orbit s x n]

end Setup

/-! ### Inverse letters and clipping to a finite interval -/

def signed (σ : α → Bool) (F : α → Line) (a : α) : Line :=
  if σ a then (F a)⁻¹ else F a

/-- Mathlib's free words use `true` for a forward letter. -/
theorem eval_free (F : α → Line) (w : List (α × Bool)) :
    eval (signed (fun i : α × Bool => !i.2) (fun i => F i.1)) w =
      FreeGroup.lift F (FreeGroup.mk w) := by
  have e : signed (fun i : α × Bool => !i.2) (fun i => F i.1) =
      (fun i : α × Bool => cond i.2 (F i.1) (F i.1)⁻¹) := by
    funext i
    rcases i with ⟨a, b⟩
    cases b <;> rfl
  rw [e, eval, FreeGroup.lift_mk]

theorem inv_displacement {f : Line} (h : ∀ z, |f z - z| ≤ R) (y : ℝ) :
    |f⁻¹ y - y| ≤ R := by
  have h' := h (f.symm y)
  rw [f.apply_symm_apply, abs_sub_comm] at h'
  exact h'

theorem inv_agree {f g : Line} {y : ℝ} (e : f (f⁻¹ y) = g (f⁻¹ y)) :
    f⁻¹ y = g⁻¹ y := by
  apply g.injective
  rw [← e]
  exact (f.apply_symm_apply y).trans (g.apply_symm_apply y).symm

theorem budget_signed (σ : α → Bool) (hR : 0 ≤ R)
    (h : ∀ a ∈ w, ∀ y, |F a y - y| ≤ R)
    (hL : w.length * R ≤ L) : Budget (signed σ F) w L := by
  apply budget_of_letters hR _ hL
  intro a ha y
  unfold signed
  split
  · exact inv_displacement (h a ha) y
  · exact h a ha y

theorem maps_tile {f : Line} {t : Tile} (hl : f t.lo = t.lo) (hr : f t.hi = t.hi) :
    MapsTo f t.carrier t.carrier := by
  intro y hy
  have h₁ := f.monotone hy.1
  have h₂ := f.monotone hy.2
  rw [hl] at h₁
  rw [hr] at h₂
  exact ⟨h₁, h₂⟩

/-- Fixed letters need no support restriction. For a varying forward letter,
preserving each selected tile suffices to obtain locality for its inverse. -/
theorem Local.signed_rule (h : Local T A w) (σ : α → Bool)
    (pres : ∀ s t, ∀ a ∈ w, A s a = A t a ∨
      ∀ i, MapsTo (A s a) (T i).carrier (T i).carrier) :
    Local T (fun s => signed σ (A s)) w := by
  intro s t a ha y hy
  change signed σ (A s) a y = signed σ (A t) a y
  unfold signed
  split
  · rcases pres s t a ha with he | hm
    · rw [he]
    apply inv_agree
    apply h s t a ha
    intro i hi
    apply hy i
    have ht := hm i hi
    rwa [RelIso.apply_inv_self] at ht
  · exact h s t a ha y hy

/-- Clipping needs one extra letter of forward agreement to get inverse agreement.
The clipped maps need no displacement estimate of their own. -/
theorem signed_matches (σ : α → Bool) {a b : ℝ}
    (hR : 0 ≤ R) (h : ∀ i ∈ w, ∀ y, |F i y - y| ≤ R)
    (e : Matches F G w (Icc (a - D - R) (b + D + R))) (hx : x ∈ Icc a b) :
    Matches (signed σ F) (signed σ G) w {y | |y - x| ≤ D} := by
  intro i hi y hy
  obtain ⟨yl, yu⟩ := abs_le.mp (show |y - x| ≤ D from hy)
  unfold signed
  split
  · apply inv_agree
    obtain ⟨zl, zu⟩ := abs_le.mp (inv_displacement (h i hi) y)
    exact e i hi _ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · exact e i hi y ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem clip_traces {a b : ℝ} {σ : α → Bool}
    (u : Setup T (fun s => signed σ (A s)) w base M H L D) (s : ι → P)
    (hR : 0 ≤ R) (h : ∀ i ∈ w, ∀ y, |A s i y - y| ≤ R)
    (e : Matches (A s) G w (Icc (a - D - R) (b + D + R))) (hx : x ∈ Icc a b) :
    SameTrace (signed σ (A s)) (signed σ G) w x :=
  u.compare s (signed_matches σ hR h e hx)

/-! ### Testing a moving baseline -/

theorem dense_move {f : Line} (hf : f ≠ 1) (hs : Dense S) : ∃ x ∈ S, f x ≠ x := by
  by_contra h
  apply hf
  apply OrderIso.ext
  apply Continuous.ext_on hs f.continuous (1 : Line).continuous
  intro y hy
  change f y = y
  by_contra hne
  exact h ⟨y, hy, hne⟩

/-- When the letters preserve a test set in both directions, the value of a
signed word at a test point can be prescribed using only finitely many
forward evaluations with inputs and outputs in that set. -/
theorem finite_tests (σ : α → Bool) (hx : x ∈ S)
    (pres : ∀ a ∈ w, ∀ y ∈ S, F a y ∈ S ∧ (F a)⁻¹ y ∈ S) :
    eval (signed σ F) w x ∈ S ∧
    ∃ K : Finset (α × ℝ), (∀ k ∈ K, k.1 ∈ w ∧ k.2 ∈ S ∧ F k.1 k.2 ∈ S) ∧
      ∀ G : α → Line, (∀ k ∈ K, F k.1 k.2 = G k.1 k.2) →
        eval (signed σ F) w x = eval (signed σ G) w x := by
  classical
  induction w with
  | nil => exact ⟨hx, ∅, by simp, fun _ _ => rfl⟩
  | cons a t ih =>
    obtain ⟨hy, K, hk, eq⟩ := ih (fun b hb => pres b (List.mem_cons_of_mem a hb))
    let y := eval (signed σ F) t x
    have ha : a ∈ a :: t := List.mem_cons_self ..
    have query : ∃ z ∈ S, F a z ∈ S ∧ signed σ F a y ∈ S ∧
        ∀ G : α → Line, F a z = G a z → signed σ F a y = signed σ G a y := by
      by_cases h : σ a = true
      · have hz := (pres a ha y hy).2
        have hz' : F a ((F a)⁻¹ y) ∈ S := by
          change F a ((F a).symm y) ∈ S
          rwa [(F a).apply_symm_apply]
        exact ⟨(F a)⁻¹ y, hz, hz', by simpa only [signed, ite_eq_left h] using hz,
          fun G he => by simpa only [signed, ite_eq_left h] using inv_agree he⟩
      · have hz := (pres a ha y hy).1
        exact ⟨y, hy, hz, by simpa only [signed, ite_eq_right h] using hz,
          fun G he => by simpa only [signed, ite_eq_right h] using he⟩
    obtain ⟨z, hz, hz', moved, step⟩ := query
    simp only [eval_cons]
    refine ⟨moved, insert (a, z) K, ?_, ?_⟩
    · intro k h
      rcases Finset.mem_insert.mp h with rfl | h'
      · exact ⟨ha, hz, hz'⟩
      · exact ⟨List.mem_cons_of_mem a (hk k h').1, (hk k h').2⟩
    · intro G hG
      have tail := eq G (fun k h => hG k (Finset.mem_insert_of_mem h))
      rw [← tail]
      exact step G (hG (a, z) (Finset.mem_insert_self ..))

/-- A finite interpolation property suffices to replace a moving assignment by
a moving baseline in a prescribed class. -/
theorem moving_baseline (σ : α → Bool) (hs : Dense S)
    (hf : eval (signed σ F) w ≠ 1)
    (pres : ∀ a ∈ w, ∀ y ∈ S, F a y ∈ S ∧ (F a)⁻¹ y ∈ S)
    (good : (α → Line) → Prop)
    (fill : ∀ K : Finset (α × ℝ), (∀ k ∈ K, k.1 ∈ w ∧ k.2 ∈ S ∧ F k.1 k.2 ∈ S) →
      ∃ G : α → Line, good G ∧ ∀ k ∈ K, F k.1 k.2 = G k.1 k.2) :
    ∃ G : α → Line, good G ∧ ∃ y ∈ S, eval (signed σ G) w y ≠ y := by
  obtain ⟨y, hy, hm⟩ := dense_move hf hs
  obtain ⟨_, K, hk, eq⟩ := finite_tests σ hy pres
  obtain ⟨G, hg, h⟩ := fill K hk
  exact ⟨G, hg, y, hy, fun he => hm ((eq G h).trans he)⟩

/-- A translated or reflected copy of a finite labelled trajectory only
needs to match the letter rules at its actual inputs. -/
def Copy (F : α → Line) (w : List α) (x : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ (p : List α) (a : α) (q : List α), p ++ (a :: q) = w →
    F a (φ (eval F q x)) = φ (F a (eval F q x))

theorem Copy.endpoint {φ : ℝ → ℝ} (h : Copy F w x φ) :
    eval F w (φ x) = φ (eval F w x) := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    have tail : Copy F t x φ :=
      fun p b q hpq => h (a :: p) b q (by rw [List.cons_append, hpq])
    rw [eval_cons, eval_cons, ih tail]
    exact h [] a t (List.nil_append _)

theorem witnesses_of_copies (h : Budget F w L) (hm : eval F w x ≠ x)
    (copies : ∀ a : ℝ, ∃ t c : ℝ, x + t ∈ Icc a (a + R) ∧ c - x ∈ Icc a (a + R) ∧
      Copy F w x (fun y => y + t) ∧ Copy F w x (fun y => c - y))
    (hH : R + 2 * L ≤ H) : Witnesses F w H := by
  apply witnesses_of_recurring_moves h _ hH
  intro a
  obtain ⟨t, c, ht, hc, et, ec⟩ := copies a
  have ht' : eval F w (x + t) = eval F w x + t := et.endpoint
  have hc' : eval F w (c - x) = c - eval F w x := ec.endpoint
  rcases lt_or_gt_of_ne hm with hl | hr
  · exact ⟨x + t, ht, c - x, hc, by linarith, by linarith⟩
  · exact ⟨c - x, hc, x + t, ht, by linarith, by linarith⟩

/-! ### Cut corrections and interior fragments -/

/-- The correction is on the left in the product. -/
def corrected (J f : Line) (n : ℕ) : Line := J⁻¹ * f ^ n

theorem SameTrace.corrected_eq (h : SameTrace F G w x) (J : Line) (n : ℕ) :
    corrected J (eval F w) n x = corrected J (eval G w) n x :=
  congrArg J.symm (h.natPower n)

/-- One correction computed at baseline works for all assignments. -/
theorem Setup.corrected_fixed (u : Setup T A w base M H L D) {c : ℝ} {J : Line} {n : ℕ}
    (far : ∀ i, ∀ y ∈ (T i).carrier, 2 * D < |y - c|)
    (he : ∀ y, |y - c| ≤ D → J y = (eval (A base) w ^ n) y)
    (s : ι → P) (hx : |x - c| ≤ D) : corrected J (eval (A s) w) n x = x := by
  rw [(u.at_cut far hx s base).corrected_eq J n]
  change J.symm ((eval (A base) w ^ n) x) = x
  rw [← he x hx, J.symm_apply_apply]

theorem factor (J f : Line) (n : ℕ) : f ^ n = J * corrected J f n := by
  rw [corrected, ← mul_assoc, mul_inv_cancel, one_mul]

theorem fragment {f : Line} {t : Tile} (hl : f t.lo = t.lo) (hr : f t.hi = t.hi) :
    ∃ g : Line, (∀ y ∈ t.carrier, g y = f y) ∧ (∀ y ∉ t.carrier, g y = y) := by
  classical
  let g : ℝ → ℝ := fun y => if y ∈ t.carrier then f y else y
  have inside : ∀ y ∈ t.carrier, g y = f y := fun y hy => ite_eq_left hy
  have outside : ∀ y ∉ t.carrier, g y = y := fun y hy => ite_eq_right hy
  have maps := maps_tile hl hr
  have mono : StrictMono g := by
    intro y z hyz
    by_cases hy : y ∈ t.carrier
    · rw [inside y hy]
      by_cases hz : z ∈ t.carrier
      · rw [inside z hz]
        exact f.strictMono hyz
      · rw [outside z hz]
        have hz' : t.hi < z := lt_of_not_ge (fun h => hz ⟨hy.1.trans hyz.le, h⟩)
        exact (maps hy).2.trans_lt hz'
    · rw [outside y hy]
      by_cases hz : z ∈ t.carrier
      · rw [inside z hz]
        have hy' : y < t.lo := lt_of_not_ge (fun h => hy ⟨h, hyz.le.trans hz.2⟩)
        exact hy'.trans_le (maps hz).1
      · rwa [outside z hz]
  have onto : Function.Surjective g := by
    intro y
    by_cases hy : y ∈ t.carrier
    · have h₁ : f.symm t.lo = t.lo := by
        exact (congrArg f.symm hl.symm).trans (f.symm_apply_apply _)
      have h₂ : f.symm t.hi = t.hi := by
        exact (congrArg f.symm hr.symm).trans (f.symm_apply_apply _)
      exact ⟨f.symm y, (inside _ (maps_tile h₁ h₂ hy)).trans (f.apply_symm_apply y)⟩
    · exact ⟨y, outside y hy⟩
  exact ⟨StrictMono.orderIsoOfSurjective g mono onto, inside, outside⟩

/-- Attach two line maps at a common value. -/
theorem splice {f g : Line} {c : ℝ} (he : f c = g c) :
    ∃ h : Line, (∀ y, y ≤ c → h y = f y) ∧ (∀ y, c ≤ y → h y = g y) := by
  let h : ℝ → ℝ := fun y => if y ≤ c then f y else g y
  have left : ∀ y, y ≤ c → h y = f y := fun y hy => ite_eq_left hy
  have right : ∀ y, c ≤ y → h y = g y := by
    intro y hy
    rcases hy.eq_or_lt with e | e
    · subst y
      exact (left c le_rfl).trans he
    · exact ite_eq_right e.not_ge
  have mono : StrictMono h := by
    intro y z hyz
    rcases le_or_gt z c with hz | hz
    · rw [left y (hyz.le.trans hz), left z hz]
      exact f.strictMono hyz
    rcases le_or_gt c y with hy | hy
    · rw [right y hy, right z (hy.trans hyz.le)]
      exact g.strictMono hyz
    rw [left y hy.le, right z hz.le]
    exact (f.strictMono hy).trans (he.trans_lt (g.strictMono hz))
  have onto : Function.Surjective h := by
    intro y
    rcases le_total y (f c) with hy | hy
    · obtain ⟨z, rfl⟩ := f.surjective y
      exact ⟨z, left z (f.le_iff_le.mp hy)⟩
    · rw [he] at hy
      obtain ⟨z, rfl⟩ := g.surjective y
      exact ⟨z, right z (g.le_iff_le.mp hy)⟩
  exact ⟨StrictMono.orderIsoOfSurjective h mono onto, left, right⟩

/-- The two supplied interpolation charts suffice. The middle map may be a
non-PL word power, and no choice about it is made in the interpolation. -/
theorem cut_map {f l r : Line} {c : ℝ} (hd : 0 < D)
    (ll : l (c - 3 * D) = c - 3 * D) (lr : l (c - D) = f (c - D))
    (rl : f (c + D) = r (c + D)) (rr : r (c + 3 * D) = c + 3 * D) :
    ∃ j : Line, (∀ y, |y - c| ≤ D → j y = f y) ∧
      (∀ y, 3 * D ≤ |y - c| → j y = y) ∧
      (∀ y ∈ Icc (c - 3 * D) (c - D), j y = l y) ∧
      (∀ y ∈ Icc (c + D) (c + 3 * D), j y = r y) := by
  obtain ⟨a, al, ar⟩ := splice lr
  obtain ⟨b, bl, br⟩ := splice ((ar (c + D) (by linarith)).trans rl)
  have h₁ : b (c - 3 * D) = c - 3 * D := by
    rw [bl _ (by linarith), al _ (by linarith), ll]
  have h₂ : b (c + 3 * D) = c + 3 * D := by
    rw [br _ (by linarith), rr]
  let t : Tile := ⟨c - 3 * D, c + 3 * D, by linarith⟩
  obtain ⟨j, inside, outside⟩ := fragment (t := t) h₁ h₂
  have mid : ∀ y, c - 3 * D ≤ y → y ≤ c + 3 * D → j y = b y :=
    fun y hy₁ hy₂ => inside y ⟨hy₁, hy₂⟩
  refine ⟨j, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨h, k⟩ := abs_le.mp hy
    rw [mid y (by linarith) (by linarith), bl _ (by linarith), ar _ (by linarith)]
  · intro y hy
    by_cases h : y ∈ t.carrier
    · have h₃ : c - 3 * D ≤ y := h.1
      have h₄ : y ≤ c + 3 * D := h.2
      rw [inside y h]
      rcases le_abs.mp hy with e | e
      · rwa [show y = c + 3 * D by linarith]
      · rwa [show y = c - 3 * D by linarith]
    · exact outside y h
  · intro y hy
    rw [mid y hy.1 (by linarith [hy.2]), bl _ (by linarith [hy.2]), al y hy.2]
  · intro y hy
    rw [mid y (by linarith [hy.1]) hy.2, br y hy.1]

/-- A simultaneous map on any separated collection, with no local finiteness
assumption. Endpoint continuity follows from the resulting order isomorphism. -/
theorem paste (sep : Spaced T 0) (f : ι → Line)
    (hl : ∀ i, f i (T i).lo = (T i).lo) (hr : ∀ i, f i (T i).hi = (T i).hi) :
    ∃ g : Line, (∀ i, ∀ y ∈ (T i).carrier, g y = f i y) ∧
      (∀ y, (∀ i, y ∉ (T i).carrier) → g y = y) := by
  classical
  let hit (y : ℝ) := ∃ i, y ∈ (T i).carrier
  let g (y : ℝ) := if h : hit y then f (Classical.choose h) y else y
  have inside : ∀ i, ∀ y ∈ (T i).carrier, g y = f i y := by
    intro i y hy
    have h : hit y := ⟨i, hy⟩
    have hj : y ∈ (T (Classical.choose h)).carrier := Classical.choose_spec h
    have e : Classical.choose h = i := by
      by_contra hne
      rcases sep _ _ hne with e | e
      · linarith [hj.2, hy.1]
      · linarith [hy.2, hj.1]
    unfold g
    rw [dite_eq_left h, e]
  have outside : ∀ y, ¬ hit y → g y = y := fun _ hy => dite_eq_right hy
  have maps (i : ι) := maps_tile (hl i) (hr i)
  have mono : StrictMono g := by
    intro y z hyz
    by_cases hy : hit y
    · obtain ⟨i, hi⟩ := hy
      rw [inside i y hi]
      by_cases hz : hit z
      · obtain ⟨j, hj⟩ := hz
        rw [inside j z hj]
        by_cases h : i = j
        · subst j
          exact (f i).strictMono hyz
        rcases sep i j h with e | e
        · linarith [(maps i hi).2, (maps j hj).1]
        · linarith [hi.1, hj.2]
      · rw [outside z hz]
        have h : (T i).hi < z := lt_of_not_ge (fun e => hz ⟨i, hi.1.trans hyz.le, e⟩)
        exact (maps i hi).2.trans_lt h
    · rw [outside y hy]
      by_cases hz : hit z
      · obtain ⟨j, hj⟩ := hz
        rw [inside j z hj]
        have h : y < (T j).lo := lt_of_not_ge (fun e => hy ⟨j, e, hyz.le.trans hj.2⟩)
        exact h.trans_le (maps j hj).1
      · rwa [outside z hz]
  have onto : Function.Surjective g := by
    intro y
    by_cases hy : hit y
    · obtain ⟨i, hi⟩ := hy
      obtain ⟨z, rfl⟩ := (f i).surjective y
      have hz : z ∈ (T i).carrier := by
        constructor
        · apply (f i).le_iff_le.mp
          rw [hl]
          exact hi.1
        · apply (f i).le_iff_le.mp
          rw [hr]
          exact hi.2
      exact ⟨z, inside i z hz⟩
    · exact ⟨y, outside y hy⟩
  exact ⟨StrictMono.orderIsoOfSurjective g mono onto, inside,
    fun y hy => outside y (fun h => let ⟨i, hi⟩ := h; hy i hi)⟩

theorem eval_fixes (e : ∀ a ∈ w, F a x = x) : eval F w x = x := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    rw [eval_cons, ih (fun i hi => e i (List.mem_cons_of_mem a hi)), e a (List.mem_cons_self ..)]

/-- A finite color list can represent infinitely many disjoint occurrences.
The other colors fix both the input and the output of the active one. -/
theorem eval_one_color {i : α} {y : ℝ} (hn : w.Nodup) (hi : i ∈ w) (e : F i x = y)
    (other : ∀ j ∈ w, j ≠ i → F j x = x ∧ F j y = y) : eval F w x = y := by
  induction w with
  | nil => cases hi
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hn
    rw [eval_cons]
    rcases List.mem_cons.mp hi with rfl | hi
    · have eh : ∀ j ∈ t, F j x = x := by
        intro j hj
        exact (other j (List.mem_cons_of_mem _ hj) (fun h => ha (h ▸ hj))).1
      rw [eval_fixes eh, e]
    · have hai : a ≠ i := fun h => ha (h.symm ▸ hi)
      rw [ih ht hi (fun j hj => other j (List.mem_cons_of_mem a hj)),
        (other a (List.mem_cons_self ..) hai).2]

/-- Multiplying the simultaneous maps recovers the original map. Their
specified regions may overlap at fixed points, such as shared cuts. -/
theorem factor_by_color {f : Line} {U : α → Set ℝ} (hn : w.Nodup)
    (inside : ∀ i ∈ w, ∀ x ∈ U i, F i x = f x)
    (outside : ∀ i ∈ w, ∀ x ∉ U i, F i x = x)
    (cover : ∀ x, f x ≠ x → ∃ i ∈ w, x ∈ U i)
    (overlap : ∀ i ∈ w, ∀ j ∈ w, i ≠ j → ∀ x ∈ U i, x ∈ U j → f x = x) :
    eval F w = f := by
  apply OrderIso.ext
  funext x
  by_cases e : f x = x
  · rw [e]
    apply eval_fixes
    intro i hi
    by_cases hx : x ∈ U i
    · exact (inside i hi x hx).trans e
    · exact outside i hi x hx
  obtain ⟨i, hi, hx⟩ := cover x e
  have move := inside i hi x hx
  have image : f x ∈ U i := by
    by_contra h
    exact e ((F i).injective ((outside i hi (f x) h).trans move.symm))
  apply eval_one_color hn hi move
  intro j hj hji
  constructor
  · exact outside j hj _ (fun h => e (overlap j hj i hi hji x h hx))
  · exact outside j hj _ (fun h => e (f.injective (overlap j hj i hi hji _ h image)))

/-! ### Simultaneous cut correction -/

def around (c : ℝ) {D : ℝ} (hd : 0 < D) : Tile :=
  ⟨c - 3 * D, c + 3 * D, by linarith⟩

/-- The interpolation charts supply their endpoint data only at baseline.
There may be infinitely many cuts. One global correction is valid for
every parameter assignment. -/
theorem Setup.charted_corrections {κ : Type*} (u : Setup T A w base M H L D) (n : ℕ)
    (c : κ → ℝ) (sep : Spaced (fun j => around (c j) u.radius_pos) 0)
    (far : ∀ j i, ∀ y ∈ (T i).carrier, 2 * D < |y - c j|)
    (l r : κ → Line)
    (fill : ∀ j, l j (c j - 3 * D) = c j - 3 * D ∧
      l j (c j - D) = (eval (A base) w ^ n) (c j - D) ∧
      (eval (A base) w ^ n) (c j + D) = r j (c j + D) ∧ r j (c j + 3 * D) = c j + 3 * D) :
    ∃ J : Line, (∀ j y, |y - c j| ≤ D → J y = (eval (A base) w ^ n) y) ∧
      (∀ y, (∀ j, 3 * D ≤ |y - c j|) → J y = y) ∧
      (∀ j, ∀ y ∈ Icc (c j - 3 * D) (c j - D), J y = l j y) ∧
      (∀ j, ∀ y ∈ Icc (c j + D) (c j + 3 * D), J y = r j y) ∧
      (∀ s j y, |y - c j| ≤ D → corrected J (eval (A s) w) n y = y) := by
  classical
  have pieces : ∀ j, ∃ g : Line,
      (∀ y, |y - c j| ≤ D → g y = (eval (A base) w ^ n) y) ∧
      (∀ y, 3 * D ≤ |y - c j| → g y = y) ∧
      (∀ y ∈ Icc (c j - 3 * D) (c j - D), g y = l j y) ∧
      (∀ y ∈ Icc (c j + D) (c j + 3 * D), g y = r j y) := by
    intro j
    obtain ⟨hl, hlf, hfr, hr⟩ := fill j
    exact cut_map (c := c j) u.radius_pos hl hlf hfr hr
  choose g mid off gl gr using pieces
  have hl : ∀ j, g j (around (c j) u.radius_pos).lo = (around (c j) u.radius_pos).lo := by
    intro j
    exact off j _ (le_abs.mpr (Or.inr (by dsimp [around]; linarith)))
  have hr : ∀ j, g j (around (c j) u.radius_pos).hi = (around (c j) u.radius_pos).hi := by
    intro j
    exact off j _ (le_abs.mpr (Or.inl (by dsimp [around]; linarith)))
  obtain ⟨J, inside, outside⟩ := paste sep g hl hr
  have he : ∀ j y, |y - c j| ≤ D → J y = (eval (A base) w ^ n) y := by
    intro j y hy
    obtain ⟨lo, hi⟩ := abs_le.mp hy
    have mem : y ∈ (around (c j) u.radius_pos).carrier := by
      change c j - 3 * D ≤ y ∧ y ≤ c j + 3 * D
      exact ⟨by linarith [u.radius_pos], by linarith [u.radius_pos]⟩
    exact (inside j y mem).trans (mid j y hy)
  refine ⟨J, he, ?_, ?_, ?_, fun s j y hy => u.corrected_fixed (far j) (he j) s hy⟩
  · intro y hy
    by_cases hit : ∃ j, y ∈ (around (c j) u.radius_pos).carrier
    · obtain ⟨j, hj⟩ := hit
      exact (inside j y hj).trans (off j y (hy j))
    · exact outside y (fun j hj => hit ⟨j, hj⟩)
  · intro j y hy
    apply Eq.trans _ (gl j y hy)
    apply inside j y
    change c j - 3 * D ≤ y ∧ y ≤ c j + 3 * D
    exact ⟨hy.1, by linarith [u.radius_pos, hy.2]⟩
  · intro j y hy
    apply Eq.trans _ (gr j y hy)
    apply inside j y
    change c j - 3 * D ≤ y ∧ y ≤ c j + 3 * D
    exact ⟨by linarith [u.radius_pos, hy.1], hy.2⟩

theorem Setup.corrections {κ : Type*} (u : Setup T A w base M H L D) (n : ℕ)
    (c : κ → ℝ) (sep : Spaced (fun j => around (c j) u.radius_pos) 0)
    (far : ∀ j i, ∀ y ∈ (T i).carrier, 2 * D < |y - c j|)
    (fill : ∀ j, ∃ l r : Line, l (c j - 3 * D) = c j - 3 * D ∧
      l (c j - D) = (eval (A base) w ^ n) (c j - D) ∧
      (eval (A base) w ^ n) (c j + D) = r (c j + D) ∧ r (c j + 3 * D) = c j + 3 * D) :
    ∃ J : Line, (∀ j y, |y - c j| ≤ D → J y = (eval (A base) w ^ n) y) ∧
      (∀ y, (∀ j, 3 * D ≤ |y - c j|) → J y = y) ∧
      (∀ s j y, |y - c j| ≤ D → corrected J (eval (A s) w) n y = y) := by
  choose l r ll lr rl rr using fill
  obtain ⟨J, he, ho, _, _, hf⟩ := u.charted_corrections n c sep far l r
    (fun j => ⟨ll j, lr j, rl j, rr j⟩)
  exact ⟨J, he, ho, hf⟩

/-- Affine two-point interpolation in the ambient order group. No dyadic
regularity is asserted for this auxiliary choice of charts. -/
theorem two_points {a b p q : ℝ} (hab : a < b) (hpq : p < q) :
    ∃ f : Line, f a = p ∧ f b = q := by
  let m := (q - p) / (b - a)
  have hm : 0 < m := div_pos (sub_pos.mpr hpq) (sub_pos.mpr hab)
  let f (x : ℝ) := m * (x - a) + p
  have mono : StrictMono f := by
    intro x y hxy
    exact add_lt_add_left (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy a) hm) p
  have onto : Function.Surjective f := by
    intro y
    refine ⟨(y - p) / m + a, ?_⟩
    dsimp [f]
    rw [add_sub_cancel_right, mul_div_cancel₀ _ hm.ne', sub_add_cancel]
  refine ⟨StrictMono.orderIsoOfSurjective f mono onto, ?_, ?_⟩
  · change f a = p
    simp [f]
  · change (q - p) / (b - a) * (b - a) + p = q
    rw [div_mul_cancel₀ _ (sub_pos.mpr hab).ne', sub_add_cancel]

/-- At the level of order isomorphisms the correction exists from separation
alone. To preserve a more restrictive class use `Setup.corrections` with
appropriate interpolation charts instead. -/
theorem Setup.order_corrections {κ : Type*} (u : Setup T A w base M H L D) (n : ℕ)
    (c : κ → ℝ) (sep : Spaced (fun j => around (c j) u.radius_pos) 0)
    (far : ∀ j i, ∀ y ∈ (T i).carrier, 2 * D < |y - c j|) :
    ∃ J : Line, (∀ j y, |y - c j| ≤ D → J y = (eval (A base) w ^ n) y) ∧
      (∀ y, (∀ j, 3 * D ≤ |y - c j|) → J y = y) ∧
      (∀ s j y, |y - c j| ≤ D → corrected J (eval (A s) w) n y = y) := by
  apply u.corrections n c sep far
  intro j
  have hd := u.radius_pos
  have low : |c j - D - c j| ≤ D := abs_le.mpr ⟨by linarith, by linarith⟩
  have high : |c j + D - c j| ≤ D := abs_le.mpr ⟨by linarith, by linarith⟩
  have hl := (abs_lt.mp (u.cut_image low base n)).1
  have hr := (abs_lt.mp (u.cut_image high base n)).2
  obtain ⟨l, ll, lr⟩ := two_points (show c j - 3 * D < c j - D by linarith)
    (show c j - 3 * D < (eval (A base) w ^ n) (c j - D) by linarith)
  obtain ⟨r, rl, rr⟩ := two_points (show c j + D < c j + 3 * D by linarith)
    (show (eval (A base) w ^ n) (c j + D) < c j + 3 * D by linarith)
  exact ⟨l, r, ll, lr, rl.symm, rr⟩

theorem word_preserves (h : ∀ i ∈ w, ∀ y, F i y ∈ S ↔ y ∈ S) :
    ∀ y, eval F w y ∈ S ↔ y ∈ S := by
  induction w with
  | nil => exact fun _ => Iff.rfl
  | cons a t ih =>
    intro y
    rw [eval_cons, h a (List.mem_cons_self ..)]
    exact ih (fun i hi => h i (List.mem_cons_of_mem a hi)) y

theorem power_preserves {f : Line} (h : ∀ y, f y ∈ S ↔ y ∈ S) (n : ℕ) :
    ∀ y, (f ^ n) y ∈ S ↔ y ∈ S := by
  induction n with
  | zero => rw [pow_zero]; exact fun _ => Iff.rfl
  | succ m ih =>
    intro y
    rw [pow_succ']
    exact (h ((f ^ m) y)).trans (ih y)

/-- The interpolation interface matches dyadic two-piece charts. The correction
preserves the test subring in both directions and agrees with the supplied
class on the two transition intervals at every cut. -/
theorem Setup.subring_corrections {κ : Type*} (u : Setup T A w base M H L D) (n : ℕ)
    (c : κ → ℝ) (sep : Spaced (fun j => around (c j) u.radius_pos) 0)
    (far : ∀ j i, ∀ y ∈ (T i).carrier, 2 * D < |y - c j|)
    (B : Subring ℝ) (C : Line → Prop) (hc : ∀ j, c j ∈ B) (hd : D ∈ B)
    (letters : ∀ i ∈ w, ∀ y, A base i y ∈ B ↔ y ∈ B)
    (interpolate : ∀ {a b p q : ℝ}, a ∈ B → b ∈ B → p ∈ B → q ∈ B → a < b → p < q →
      ∃ h : Line, C h ∧ h a = p ∧ h b = q)
    (keep : ∀ {h : Line}, C h → ∀ y, h y ∈ B ↔ y ∈ B) :
    ∃ J : Line, (∀ j y, |y - c j| ≤ D → J y = (eval (A base) w ^ n) y) ∧
      (∀ y, (∀ j, 3 * D ≤ |y - c j|) → J y = y) ∧
      (∀ s j y, |y - c j| ≤ D → corrected J (eval (A s) w) n y = y) ∧
      (∀ y, J y ∈ B ↔ y ∈ B) ∧
      (∀ j, ∃ l r : Line, C l ∧ C r ∧
        (∀ y ∈ Icc (c j - 3 * D) (c j - D), J y = l y) ∧
        (∀ y ∈ Icc (c j + D) (c j + 3 * D), J y = r y)) := by
  have hp := power_preserves
    (word_preserves (F := A base) (w := w) (S := (B : Set ℝ)) letters) n
  have h3 : 3 * D ∈ B := B.mul_mem (by simp) hd
  have charts : ∀ j, ∃ l r : Line, C l ∧ C r ∧
      l (c j - 3 * D) = c j - 3 * D ∧ l (c j - D) = (eval (A base) w ^ n) (c j - D) ∧
      (eval (A base) w ^ n) (c j + D) = r (c j + D) ∧ r (c j + 3 * D) = c j + 3 * D := by
    intro j
    have hd' := u.radius_pos
    have low : |c j - D - c j| ≤ D := abs_le.mpr ⟨by linarith, by linarith⟩
    have high : |c j + D - c j| ≤ D := abs_le.mpr ⟨by linarith, by linarith⟩
    have hl := (abs_lt.mp (u.cut_image low base n)).1
    have hr := (abs_lt.mp (u.cut_image high base n)).2
    have a := B.sub_mem (hc j) h3
    have b := B.sub_mem (hc j) hd
    have p := B.add_mem (hc j) hd
    have q := B.add_mem (hc j) h3
    obtain ⟨l, h₁, ll, lr⟩ := interpolate a b a ((hp _).mpr b) (by linarith) (by linarith)
    obtain ⟨r, h₂, rl, rr⟩ := interpolate p q ((hp _).mpr p) q (by linarith) (by linarith)
    exact ⟨l, r, h₁, h₂, ll, lr, rl.symm, rr⟩
  choose l r h₁ h₂ ll lr rl rr using charts
  obtain ⟨J, mid, off, left, right, fix⟩ := u.charted_corrections n c sep far l r
    (fun j => ⟨ll j, lr j, rl j, rr j⟩)
  refine ⟨J, mid, off, fix, ?_, fun j => ⟨l j, r j, h₁ j, h₂ j, left j, right j⟩⟩
  intro y
  by_cases ho : ∀ j, 3 * D ≤ |y - c j|
  · rw [off y ho]
  obtain ⟨j, hj⟩ := not_forall.mp ho
  obtain ⟨lo, hi⟩ := abs_lt.mp (lt_of_not_ge hj)
  by_cases h : |y - c j| ≤ D
  · rw [mid j y h]
    exact hp y
  rcases le_abs.mp (lt_of_not_ge h).le with e | e
  · rw [right j y ⟨by linarith, by linarith⟩]
    exact keep (h₂ j) y
  · rw [left j y ⟨by linarith, by linarith⟩]
    exact keep (h₁ j) y

/-! ### Confinement of varying request intervals -/

theorem near_iff {t : Tile} (hd : 0 ≤ D) :
    Near t D x ↔ x ∈ Icc (t.lo - D) (t.hi + D) := by
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨l, r⟩ := abs_le.mp h
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · intro hx
    rcases le_or_gt x t.lo with h | h
    · exact ⟨t.lo, ⟨le_rfl, t.ordered⟩, abs_le.mpr ⟨by linarith, by linarith [hx.1]⟩⟩
    rcases le_or_gt t.hi x with k | k
    · exact ⟨t.hi, ⟨t.ordered, le_rfl⟩, abs_le.mpr ⟨by linarith [hx.2], by linarith⟩⟩
    · exact ⟨x, ⟨h.le, k.le⟩, by simpa using hd⟩

/-- If each interior test point can be moved by varying just the storage
parameter, the *closed* request interval stays in its neighborhood. -/
theorem Setup.request (u : Setup T A w base M H L D) {i : ι} {a b : ℝ} {J : Line} {n : ℕ}
    (hab : a < b) (hs : Dense S)
    (vary : ∀ y ∈ Ioo a b ∩ S, ∃ s t : ι → P, (∀ j, j ≠ i → s j = t j) ∧
      corrected J (eval (A s) w) n y ≠ corrected J (eval (A t) w) n y) :
    ∀ y ∈ Icc a b, Near (T i) D y := by
  let W := Icc ((T i).lo - D) ((T i).hi + D)
  have mv : Ioo a b ∩ S ⊆ W := by
    intro y hy
    obtain ⟨s, t, he, hm⟩ := vary y hy
    apply (near_iff (t := T i) u.radius_pos.le).mp
    by_contra h
    exact hm ((u.away h he).corrected_eq J n)
  have hin : Ioo a b ⊆ W :=
    (hs.open_subset_closure_inter isOpen_Ioo).trans (closure_minimal mv isClosed_Icc)
  have hclosed := closure_minimal hin (show IsClosed W from isClosed_Icc)
  rw [closure_Ioo hab.ne] at hclosed
  exact fun _ hy => (near_iff u.radius_pos.le).mpr (hclosed hy)

theorem request_avoids_cut {t : Tile} {a b c : ℝ} (hd : 0 ≤ D) (hab : a ≤ b)
    (near : ∀ y ∈ Icc a b, Near t D y) (far : ∀ y ∈ t.carrier, 2 * D < |y - c|) :
    b < c - D ∨ c + D < a := by
  by_contra! h
  have hx : max a (c - D) ∈ Icc a b := ⟨le_max_left _ _, max_le hab h.1⟩
  have he : |max a (c - D) - c| ≤ D := by
    apply abs_le.mpr
    exact ⟨by linarith [le_max_right a (c - D)],
      by linarith [max_le h.2 (show c - D ≤ c + D by linarith)]⟩
  obtain ⟨y, hy, hy'⟩ := near _ hx
  have hi := (abs_sub_le y _ c).trans (add_le_add hy' he)
  linarith [far y hy]

#print axioms moving_baseline
#print axioms witnesses_of_copies
#print axioms Setup.unique_visit
#print axioms Setup.near
#print axioms Setup.away
#print axioms Setup.corrected_fixed
#print axioms SameTrace.reverse
#print axioms Local.signed_rule
#print axioms clip_traces
#print axioms fragment
#print axioms cut_map
#print axioms paste
#print axioms factor_by_color
#print axioms Setup.corrections
#print axioms Setup.order_corrections
#print axioms Setup.subring_corrections
#print axioms Setup.request
#print axioms request_avoids_cut

end

end K2179.Barriers
