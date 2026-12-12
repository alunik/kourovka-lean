import K2179.Stages
import K2179.Guarded
import K2179.Barriers
import K2179.Prepared

/-!
# Simultaneous spacing of the two selected tiles in each parent

Integer coordinates here are doubled sites. A selected child is indexed by
the midpoint of its parent and a bit, false for U and true for V. These
names stay fixed under reversal of the physical ordering of the children.
-/

namespace K2179.Spacing

open K2179.Recurrence K2179.Selectors K2179.Stages K2179.Units
open K2179.Barriers (Tile)

noncomputable section

variable {P : ℤ → Prop} {r R : ℕ} {D : ℝ} {G : Grid}

/-- A finite window at the oriented midpoint determines the positions and
radii of both children. The guard is measured in doubled integer coordinates. -/
structure Selection (P : ℤ → Prop) (D : ℝ) where
  Q : ℤ → Prop
  s : ℕ
  cuts : Cuts ternary Q s
  sub : ∀ t, Q t → P t
  guard : ℤ
  pos : 0 < D
  large : 12 * D < (guard : ℝ)
  n : ℕ
  table : Window n → Plan
  fits : ∀ p d, Parent ternary Q p d →
    Fits ternary P guard p d (table (word ternary n p))

theorem select (hp : Cuts ternary P r) (hd : 0 < D) : Nonempty (Selection P D) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (12 * D)
  obtain ⟨Q, s, hQ, sub, n, _, table, fit⟩ :=
    guarded_coarsening hp ternary_quasiPeriodic (k : ℤ) (by omega)
  exact ⟨⟨Q, s, hQ, sub, k, hd, by simpa using hk, n, table, fit⟩⟩

theorem next_cases {a b c d : ℤ} (h : Next P a b) (k : Next P c d) :
    b ≤ c ∨ d ≤ a ∨ (a = c ∧ b = d) := by
  rcases lt_trichotomy a c with e | e | e
  · exact Or.inl (le_of_not_gt fun ht => h.2.2.2 c e ht k.1)
  · subst c
    have hh := h.2.2.1
    have hk := k.2.2.1
    have e₁ : b ≤ d := le_of_not_gt fun ht => h.2.2.2 d hk ht k.2.1
    have e₂ : d ≤ b := le_of_not_gt fun ht => k.2.2.2 b hh ht h.2.1
    exact Or.inr (Or.inr ⟨rfl, le_antisymm e₁ e₂⟩)
  · exact Or.inr (Or.inl (le_of_not_gt fun ht => k.2.2.2 a e ht h.1))

theorem radius_unique {m d e : ℤ} (h : Next P (m-d) (m+d)) (k : Next P (m-e) (m+e)) :
    d = e := by
  have hh := h.2.2.1
  have hk := k.2.2.1
  rcases next_cases h k with a | a | a <;> omega

namespace Selection

variable (L : Selection P D)

abbrev ParentId := {m : ℤ // Midpoint L.Q m}
abbrev Index := L.ParentId × Bool
abbrev Cut := {c : ℤ // L.Q c}

def occ (j : L.ParentId) : Occ := ⟨j.val, ternary j.val⟩
def radius (j : L.ParentId) : ℤ := j.property.choose
def start (j : L.ParentId) : ℤ := j.val - L.radius j
def stop (j : L.ParentId) : ℤ := j.val + L.radius j
def plan (j : L.ParentId) : Plan := L.table (word ternary L.n (L.occ j))

theorem next (j : L.ParentId) : Next L.Q (L.start j) (L.stop j) := j.property.choose_spec

theorem parent (j : L.ParentId) : Parent ternary L.Q (L.occ j) (L.radius j) :=
  ⟨rfl, L.next j⟩

theorem fit (j : L.ParentId) :
    Fits ternary P L.guard (L.occ j) (L.radius j) (L.plan j) :=
  L.fits _ _ (L.parent j)

theorem guard_pos : 0 < L.guard := by
  have h : 0 < (L.guard : ℝ) := by linarith [L.large, L.pos]
  exact_mod_cast h

def offset (i : L.Index) : ℤ := if i.2 then (L.plan i.1).v else (L.plan i.1).u
def width (i : L.Index) : ℤ := if i.2 then (L.plan i.1).dv else (L.plan i.1).du
def centre (i : L.Index) : ℤ := (L.occ i.1).atOffset (L.offset i)
def lo (i : L.Index) : ℤ := L.centre i - L.width i
def hi (i : L.Index) : ℤ := L.centre i + L.width i

theorem child (i : L.Index) : Child ternary P (L.occ i.1) (L.offset i) (L.width i) := by
  rcases i with ⟨j, _ | _⟩
  · exact (L.fit j).1
  · exact (L.fit j).2.1

theorem old (i : L.Index) : Next P (L.lo i) (L.hi i) := (L.child i).1
theorem midpoint (i : L.Index) : Midpoint P (L.centre i) := ⟨L.width i, L.old i⟩
theorem aligned (i : L.Index) : ternary (L.centre i) = ternary i.1.val :=
  (sign_agrees ..).mp (L.child i).2

theorem distinguished (ht : Tiling G P r R) (i : L.Index) : Marked G (L.centre i) :=
  ht.distinguished _ (L.midpoint i)

theorem width_pos (i : L.Index) : 0 < L.width i := by
  have h := (L.old i).2.2.1
  unfold lo hi at h
  omega

theorem margins (i : L.Index) :
    L.start i.1 + L.guard < L.lo i ∧ L.hi i + L.guard < L.stop i.1 := by
  rcases i with ⟨j, b⟩
  obtain ⟨_, _, h₀, h₁, h₂⟩ := L.fit j
  have hu : 0 < (L.plan j).du := L.width_pos (j, false)
  have hv : 0 < (L.plan j).dv := L.width_pos (j, true)
  have hg := L.guard_pos
  cases b <;> cases he : ternary j.val <;>
    simp [start, stop, lo, hi, centre, offset, width, occ, Occ.atOffset, he] <;> omega

theorem siblings (j : L.ParentId) :
    L.hi (j, false) + L.guard < L.lo (j, true) ∨
    L.hi (j, true) + L.guard < L.lo (j, false) := by
  have h := (L.fit j).2.2.2.1
  cases he : ternary j.val <;>
    simp [lo, hi, centre, offset, width, occ, Occ.atOffset, he] <;> omega

theorem separate (i j : L.Index) (hne : i ≠ j) :
    L.hi i + L.guard < L.lo j ∨ L.hi j + L.guard < L.lo i := by
  have hi := L.margins i
  have hj := L.margins j
  have hg := L.guard_pos
  rcases next_cases (L.next i.1) (L.next j.1) with h | h | h
  · omega
  · omega
  · have e : i.1 = j.1 := by
      apply Subtype.ext
      unfold start stop at h
      omega
    rcases i with ⟨p, a⟩
    rcases j with ⟨q, b⟩
    change p = q at e
    subst q
    cases a <;> cases b
    · exact (hne rfl).elim
    · exact L.siblings p
    · exact (L.siblings p).symm
    · exact (hne rfl).elim

theorem centre_injective : Function.Injective L.centre := by
  intro i j e
  by_contra hn
  have hwi := L.width_pos i
  have hwj := L.width_pos j
  have hg := L.guard_pos
  have h := L.separate i j hn
  unfold lo hi at h
  omega

/-! ## Physical intervals and separation from all new cuts -/

def coord (x : ℤ) : ℝ := (x : ℝ) / 2

theorem coord_mono : Monotone coord := by
  intro x y h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

theorem coord_dyadic (x : ℤ) : coord x ∈ Charts.dyad := by
  have ht : (2 : ℝ)⁻¹ ∈ Charts.dyad := by simpa using Charts.two_pow (-1)
  rw [coord, div_eq_mul_inv]
  exact Charts.dyad.mul_mem (by simp) ht

theorem coord_integer {x : ℤ} (he : x % 2 = 0) : coord x = ((x / 2 : ℤ) : ℝ) := by
  rw [coord, div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)]
  exact_mod_cast (show x = x / 2 * 2 by omega)

theorem gap {x y : ℤ} (h : x + L.guard < y) : coord x + 6 * D < coord y := by
  have e : (x : ℝ) + L.guard < y := by exact_mod_cast h
  unfold coord
  linarith [L.large]

def tile (i : L.Index) : Tile :=
  ⟨coord (L.lo i), coord (L.hi i), coord_mono (L.old i).2.2.1.le⟩

def cut (j : L.Cut) : ℝ := coord j.val
theorem cut_dyadic (j : L.Cut) : L.cut j ∈ Charts.dyad := coord_dyadic _

theorem spaced_six : Barriers.Spaced L.tile (6 * D) := by
  intro i j hij
  exact (L.separate i j hij).imp (L.gap) (L.gap)

theorem spaced : Barriers.Spaced L.tile (2 * D) :=
  L.spaced_six.weaken (by linarith [L.pos])

theorem parent_of_next {x y : ℤ} (h : Next L.Q x y) :
    ∃ j : L.ParentId, L.start j = x ∧ L.stop j = y := by
  have hx := L.cuts.even _ h.1
  have hy := L.cuts.even _ h.2.1
  let m := (x+y)/2
  let d := (y-x)/2
  have a : m-d = x := by unfold m d; omega
  have b : m+d = y := by unfold m d; omega
  have hmd : Next L.Q (m-d) (m+d) := by rwa [a,b]
  let j : L.ParentId := ⟨m,d,hmd⟩
  have e : L.radius j = d := radius_unique (L.next j) hmd
  exact ⟨j, by rw [start, e]; exact a, by rw [stop, e]; exact b⟩

theorem cut_gap (j k : L.Cut) (hj : j.val < k.val) : L.cut j + 6 * D < L.cut k := by
  obtain ⟨y, hy⟩ := L.cuts.frequent.has_next j.property
  have hk : y ≤ k.val := le_of_not_gt fun he => hy.2.2.2 _ hj he k.property
  obtain ⟨p, hp, hq⟩ := L.parent_of_next hy
  have a := L.margins (p, false)
  have b := (L.old (p, false)).2.2.1
  have c := L.guard_pos
  change L.start p + L.guard < L.lo (p, false) ∧
    L.hi (p, false) + L.guard < L.stop p at a
  exact L.gap (x := j.val) (y := k.val) (by omega)

/-- The separation hypothesis for the simultaneous cut corrections. -/
theorem cuts_spaced : Barriers.Spaced (fun j => Barriers.around (L.cut j) L.pos) 0 := by
  intro j k hjk
  have h : j.val ≠ k.val := fun e => hjk (Subtype.ext e)
  rcases lt_or_gt_of_ne h with h | h
  · left
    change L.cut j + 3 * D + 0 < L.cut k - 3 * D
    linarith [L.cut_gap j k h]
  · right
    change L.cut k + 3 * D + 0 < L.cut j - 3 * D
    linarith [L.cut_gap k j h]

theorem far_six (j : L.Cut) (i : L.Index) (y : ℝ) (hy : y ∈ (L.tile i).carrier) :
    6 * D < |y - L.cut j| := by
  have hh := L.next i.1
  have h : j.val ≤ L.start i.1 ∨ L.stop i.1 ≤ j.val := by
    by_contra! he
    exact hh.2.2.2 _ he.1 he.2 j.property
  have hm := L.margins i
  change coord (L.lo i) ≤ y ∧ y ≤ coord (L.hi i) at hy
  unfold cut
  rcases h with h | h
  · have e := L.gap (x := j.val) (y := L.lo i) (by omega)
    exact lt_of_lt_of_le (by linarith [hy.1] : 6 * D < y - coord j.val) (le_abs_self _)
  · have e := L.gap (x := L.hi i) (y := j.val) (by omega)
    exact lt_of_lt_of_le (by linarith [hy.2] : 6 * D < -(y - coord j.val)) (neg_le_abs _)

theorem far (j : L.Cut) (i : L.Index) (y : ℝ) (hy : y ∈ (L.tile i).carrier) :
    2 * D < |y - L.cut j| := by
  linarith [L.far_six j i y hy, L.pos]

theorem size {M : ℝ} (hb : ∀ x y, Next P x y → coord y - coord x ≤ M) (i : L.Index) :
    (L.tile i).hi - (L.tile i).lo ≤ M := hb _ _ (L.old i)

/-! ## Independent writes and localization of the actual signed letters -/

def read (q : Values) : L.Index → Parameter := fun i => q (L.centre i)

/-- Only the two guarded old midpoints in each parent receive new values. -/
def write (base : Values) (s : L.Index → Parameter) : Values := by
  classical
  exact fun m => if h : ∃ i, L.centre i = m then s h.choose else base m

theorem write_on (base : Values) (s : L.Index → Parameter) (i : L.Index) :
    L.write base s (L.centre i) = s i := by
  classical
  have h : ∃ j, L.centre j = L.centre i := ⟨i, rfl⟩
  simp only [write, dite_eq_left h]
  exact congrArg s (L.centre_injective h.choose_spec)

theorem write_off (base : Values) (s : L.Index → Parameter) (m : ℤ)
    (hm : ¬ ∃ i, L.centre i = m) : L.write base s m = base m := by
  classical
  simp only [write, dite_eq_right hm]

theorem write_injective (base : Values) : Function.Injective (L.write base) := by
  intro s t he
  funext i
  have h := congrFun he (L.centre i)
  rwa [L.write_on, L.write_on] at h

theorem write_read (base : Values) : L.write base (L.read base) = base := by
  classical
  funext m
  by_cases h : ∃ i, L.centre i = m
  · obtain ⟨i, rfl⟩ := h
    exact L.write_on _ _ _
  · exact L.write_off _ _ _ h

theorem unit_bounds (ht : Tiling G P r R) (i : L.Index) (m : ℤ)
    (hm : G.tile m = L.centre i) : L.lo i ≤ 2*m ∧ 2*m+2 ≤ L.hi i := by
  obtain ⟨d, hd, h₀, h₁⟩ := ht.centres m
  rw [hm] at hd h₀ h₁
  have e : d = L.width i := radius_unique hd (L.old i)
  subst d
  exact ⟨h₀,h₁⟩

theorem unit_mem (ht : Tiling G P r R) (i : L.Index) (x : ℝ)
    (hx : G.tile ⌊x⌋ = L.centre i) : x ∈ (L.tile i).carrier := by
  obtain ⟨h₀,h₁⟩ := L.unit_bounds ht i _ hx
  have e₀ : (L.lo i : ℝ) ≤ 2 * (⌊x⌋ : ℝ) := by exact_mod_cast h₀
  have e₁ : 2 * (⌊x⌋ : ℝ) + 2 ≤ L.hi i := by exact_mod_cast h₁
  change (L.lo i : ℝ) / 2 ≤ x ∧ x ≤ (L.hi i : ℝ) / 2
  constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]

theorem at_floor (ht : Tiling G P r R) (base : Values) (s t : L.Index → Parameter)
    (x : ℝ) (hx : ∀ i, x ∈ (L.tile i).carrier → s i = t i) :
    L.write base s (G.tile ⌊x⌋) = L.write base t (G.tile ⌊x⌋) := by
  classical
  by_cases h : ∃ i, L.centre i = G.tile ⌊x⌋
  · obtain ⟨i, he⟩ := h
    rw [← he, L.write_on, L.write_on, hx i (L.unit_mem ht i _ he.symm)]
  · rw [L.write_off _ _ _ h, L.write_off _ _ _ h]

theorem line_local (a b : Data) (x : ℝ) (h : a ⌊x⌋ = b ⌊x⌋) : line a x = line b x := by
  change action a x = action b x
  rw [action, action, h]

theorem extra_local (ht : Tiling G P r R) (base : Values) (s t : L.Index → Parameter)
    (x : ℝ) (hx : ∀ i, x ∈ (L.tile i).carrier → s i = t i) :
    G.extra (L.write base s) x = G.extra (L.write base t) x ∧
      (G.extra (L.write base s))⁻¹ x = (G.extra (L.write base t))⁻¹ x := by
  have e : G.maps (L.write base s) ⌊x⌋ = G.maps (L.write base t) ⌊x⌋ :=
    congrArg (fun q : Parameter => oriented (G.pos ⌊x⌋)
      ((G.letter ⌊x⌋).ok.family.valid q.val q.property)) (L.at_floor ht base s t x hx)
  refine ⟨line_local _ _ _ e, ?_⟩
  unfold Stage.extra
  rw [← map_inv, ← map_inv]
  exact line_local _ _ _ (congrArg Inv.inv e)

def letters (A : Alphabet) (G : Grid) (base : Values) (s : L.Index → Parameter) :=
  A.signed G (L.write base s)

theorem letters_base (A : Alphabet) (G : Grid) (base : Values) :
    L.letters A G base (L.read base) = A.signed G base := by
  unfold letters
  rw [L.write_read]

theorem local_rule (A : Alphabet) (ht : Tiling G P r R) (base : Values)
    (w : K2179.Word A.d) : Barriers.Local L.tile (L.letters A G base) w := by
  intro s t i _ x hx
  rcases i with ⟨i,b⟩
  obtain ⟨k,rfl⟩ := A.index.surjective i
  cases k with
  | none =>
    have e := L.extra_local ht base s t x hx
    cases b
    · simpa only [letters, Alphabet.signed, Barriers.signed, A.extra, Bool.not_false,
        ↓reduceIte] using e.2
    · simpa [letters, Alphabet.signed, Barriers.signed, A.extra] using e.1
  | some k => simp only [letters, Alphabet.signed, Barriers.signed, A.static]

theorem letters_dyadic (A : Alphabet) (G : Grid) (base : Values)
    (s : L.Index → Parameter) (i : Fin A.d × Bool) (x : ℝ) :
    L.letters A G base s i x ∈ Charts.dyad ↔ x ∈ Charts.dyad := by
  let f := A.tuple G (L.write base s) i.1
  have hf (y) : f y ∈ Charts.dyad ↔ y ∈ Charts.dyad :=
    A.dyadic G (L.write base s) i.1 y
  unfold letters Alphabet.signed Barriers.signed
  split
  · have e := hf (f⁻¹ x)
    rw [RelIso.apply_inv_self] at e
    exact e.symm
  · exact hf x

theorem setup (A : Alphabet) (ht : Tiling G P r R) (base : Values)
    (w : K2179.Word A.d) {M H : ℝ} (hm : 0 ≤ M)
    (hb : ∀ x y, Next P x y → coord y - coord x ≤ M) (hh : 0 < H)
    (margin : M + 4*H + w.length * 4 < D)
    (witness : Barriers.Witnesses (A.signed G base) w H) :
    Barriers.Setup L.tile (L.letters A G base) w (L.read base) M H (w.length * 4) D := by
  refine ⟨L.size hb, hm, hh, by positivity, margin, L.spaced, L.local_rule A ht base w,
    fun s => A.budget G (L.write base s) w, ?_⟩
  rwa [L.letters_base]

end Selection

theorem prepared {A : Alphabet} {w : K2179.Word A.d} (p : A.Prepared G w)
    (L : Selection p.P (p.D : ℝ)) :
    Barriers.Setup L.tile (L.letters A G p.q) w (L.read p.q) p.M p.H (w.length * 4) p.D := by
  refine L.setup A p.tiling p.q w (by positivity) ?_ p.pos p.margin p.witnesses
  intro x y h
  have he : (y : ℝ) - x ≤ 2 * (p.M : ℝ) := by exact_mod_cast p.widths x y h
  unfold Selection.coord
  linarith

theorem from_prepared {A : Alphabet} {w : K2179.Word A.d} (p : A.Prepared G w) :
    ∃ L : Selection p.P (p.D : ℝ),
      Barriers.Setup L.tile (L.letters A G p.q) w (L.read p.q) p.M p.H (w.length * 4) p.D := by
  obtain ⟨L⟩ := select p.tiling.cuts p.radius_pos
  exact ⟨L, prepared p L⟩

theorem bound (hp : Cuts ternary P r) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ x y, Next P x y → Selection.coord y - Selection.coord x ≤ M := by
  obtain ⟨B, hB, hb⟩ := hp.frequent.bounded_gaps
  refine ⟨Selection.coord B, ?_, fun x y h => ?_⟩
  · exact div_nonneg (by exact_mod_cast hB.le) (by norm_num)
  · have he := Selection.coord_mono (hb x y h)
    unfold Selection.coord at *
    push_cast at he
    linarith
end
end K2179.Spacing

#print axioms K2179.Spacing.Selection.spaced
#print axioms K2179.Spacing.Selection.cuts_spaced
#print axioms K2179.Spacing.Selection.far
#print axioms K2179.Spacing.Selection.write_injective
#print axioms K2179.Spacing.Selection.setup
#print axioms K2179.Spacing.Selection.letters_dyadic
#print axioms K2179.Spacing.from_prepared
