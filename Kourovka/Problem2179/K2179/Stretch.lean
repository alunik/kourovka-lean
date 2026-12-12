import K2179.Stages
import K2179.ChartExtension

/-!
# A finite stretch of whole units

The branch at a binary node joins the two subtree charts at their common
endpoint. On each leaf the remaining binary digits are unchanged. The
resulting line chart is globally dyadic PL, so fixed dyadic PL factors
can also be pulled back through it.
-/
namespace K2179.Stretch

open K2179.Charts (Line dyad)
open K2179.DyadicPL (PL Global)
open K2179.Insert (X Pair put)
open K2179.Split (value mirror reversePair)
open K2179.Rotations (Tree)
open K2179.Sep (front)
open K2179.Letters (Letter)
open K2179.Stages (Grid Values)
open K2179.Units (Parameter)
noncomputable section

/-! ## Global charts -/

def affine (k : ℤ) (c : ℝ) : Line where
  toFun x := 2 ^ k * x + c
  invFun y := (y - c) / 2 ^ k
  left_inv x := by dsimp only; rw [add_sub_cancel_right, mul_div_cancel_left₀ _ (by positivity)]
  right_inv y := by dsimp only; rw [mul_div_cancel₀ _ (by positivity), sub_add_cancel]
  map_rel_iff' := by
    intro x y
    exact (add_le_add_iff_right _).trans (mul_le_mul_iff_of_pos_left (by positivity))

theorem affine_global (k : ℤ) {c : ℝ} (hc : c ∈ dyad) : Global (affine k c) :=
  fun _ _ => PL.affine k c hc (fun _ _ => rfl)

variable {l r : Line} {p : ℝ}

def spliceFn (l r : Line) (p x : ℝ) : ℝ := if x ≤ p then l x else r x

theorem splice_left (l r : Line) {x : ℝ} (hx : x ≤ p) :
    spliceFn l r p x = l x := ite_eq_left hx

theorem splice_right (e : l p = r p) {x : ℝ} (hx : p ≤ x) :
    spliceFn l r p x = r x := by
  rcases hx.eq_or_lt with h | h
  · subst x
    exact (splice_left l r le_rfl).trans e
  · exact ite_eq_right h.not_ge

theorem splice_strict (e : l p = r p) : StrictMono (spliceFn l r p) := by
  intro x y h
  rcases le_or_gt y p with hy | hy
  · rw [splice_left _ _ (h.le.trans hy), splice_left _ _ hy]
    exact l.strictMono h
  rcases le_or_gt p x with hx | hx
  · rw [splice_right e hx, splice_right e hy.le]
    exact r.strictMono h
  rw [splice_left _ _ hx.le, splice_right e hy.le]
  exact (l.strictMono hx).trans (e.trans_lt (r.strictMono hy))

theorem splice_onto (e : l p = r p) : Function.Surjective (spliceFn l r p) := by
  intro y
  rcases le_total y (l p) with h | h
  · have hx : l.symm y ≤ p := by simpa using l.symm.monotone h
    exact ⟨_, (splice_left l r hx).trans (l.apply_symm_apply y)⟩
  · rw [e] at h
    have hx : p ≤ r.symm y := by simpa using r.symm.monotone h
    exact ⟨_, (splice_right e hx).trans (r.apply_symm_apply y)⟩

def splice (e : l p = r p) : Line :=
  StrictMono.orderIsoOfSurjective _ (splice_strict e) (splice_onto e)

theorem splice_global (e : l p = r p) (hp : p ∈ dyad)
    (hl : Global l) (hr : Global r) : Global (splice e) := by
  intro a b
  have left {u v : ℝ} (h : v ≤ p) : PL (splice e) u v :=
    (hl u v).congr fun _ hx => (splice_left l r (hx.2.trans h)).symm
  have right {u v : ℝ} (h : p ≤ u) : PL (splice e) u v :=
    (hr u v).congr fun _ hx => (splice_right e (h.trans hx.1)).symm
  rcases le_total b p with h | h
  · exact left h
  rcases le_total p a with k | k
  · exact right k
  exact PL.glue k h hp (left le_rfl) (right le_rfl)

theorem meet (e : l 1 = r 0) :
    (l * affine 1 0) (1/2) = (r * affine 1 (-1)) (1/2) := by
  change l ((2 : ℝ)^ (1 : ℤ) * (1/2) + 0) = r ((2 : ℝ)^ (1 : ℤ) * (1/2) + -1)
  norm_num
  exact e

def branch (e : l 1 = r 0) : Line := splice (meet e)

theorem branch_left (e : l 1 = r 0) {x : ℝ} (hx : x ≤ 1/2) :
    branch e x = l (2 * x) := by
  refine (splice_left (l * affine 1 0) (r * affine 1 (-1)) hx).trans ?_
  change l ((2 : ℝ)^ (1 : ℤ) * x + 0) = l (2 * x)
  simp

theorem branch_right (e : l 1 = r 0) {x : ℝ} (hx : 1/2 ≤ x) :
    branch e x = r (2 * x - 1) := by
  refine (splice_right (meet e) hx).trans ?_
  change r ((2 : ℝ)^ (1 : ℤ) * x + -1) = r (2 * x - 1)
  simp [sub_eq_add_neg]

theorem branch_global (e : l 1 = r 0) (hl : Global l) (hr : Global r) :
    Global (branch e) := by
  have h : (1 : ℝ)/2 ∈ dyad := by simpa using Charts.two_pow (-1)
  exact splice_global (meet e) h (hl.mul (affine_global _ dyad.zero_mem))
    (hr.mul (affine_global _ (dyad.neg_mem dyad.one_mem)))

/-- A line chart with exact tail coordinates on each ordered leaf. -/
structure Chart (t : Tree) (a : ℤ) where
  j : Line
  pl : Global j
  zero : j 0 = a
  one : j 1 = ((a + t.leaves.length : ℤ) : ℝ)
  piece : ∀ (i : Fin t.leaves.length) (x : X),
    j (value (front (Frozen.leaf t i) x)) = ((a + i.val : ℤ) : ℝ) + value x
variable {s t : Tree} {a : ℤ}

theorem leaf_left (i : Fin (Rotations.Tree.node s t).leaves.length) (h : i.val < s.leaves.length) :
    Frozen.leaf (.node s t) i = false :: Frozen.leaf s ⟨i.val, h⟩ := by
  have h' : i.val < (s.leaves.map (List.cons false)).length := by simpa using h
  cases i
  simp only [Frozen.leaf, List.get_eq_getElem, Tree.leaves, List.getElem_append_left h',
    List.getElem_map]

theorem leaf_right (i : Fin (Rotations.Tree.node s t).leaves.length) (h : s.leaves.length ≤ i.val)
    (k : i.val - s.leaves.length < t.leaves.length) :
    Frozen.leaf (.node s t) i = true :: Frozen.leaf t ⟨i.val - s.leaves.length, k⟩ := by
  have h' : (s.leaves.map (List.cons false)).length ≤ i.val := by simpa using h
  cases i
  simp only [Frozen.leaf, List.get_eq_getElem, Tree.leaves, List.getElem_append_right h',
    List.getElem_map, List.length_map]

theorem branch_zero (e : l 1 = r 0) (x : X) :
    branch e (value (Insert.cons false x)) = l (value x) := by
  have h := (Split.value_bounds x).2
  rw [Split.value_cons]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
  rw [branch_left e (by linarith), mul_div_cancel₀ _ (by norm_num)]

theorem branch_one (e : l 1 = r 0) (x : X) :
    branch e (value (Insert.cons true x)) = r (value x) := by
  have h := (Split.value_bounds x).1
  rw [Split.value_cons]
  simp only [↓reduceIte]
  rw [branch_right e (by linarith), mul_div_cancel₀ _ (by norm_num), add_sub_cancel_left]

def single (a : ℤ) : Chart .leaf a where
  j := affine 0 a
  pl := affine_global _ (by simp)
  zero := by change (2 : ℝ)^(0 : ℤ) * 0 + a = _; simp
  one := by change (2 : ℝ)^(0 : ℤ) * 1 + a = _; simp [Tree.leaves, add_comm]
  piece i x := by
    have hi : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)
    change (2 : ℝ)^(0 : ℤ) * value (front (Frozen.leaf .leaf i) x) + a = _
    have h : Frozen.leaf .leaf i = [] := by
      obtain ⟨n, hn⟩ := i
      change n = 0 at hi
      subst n
      rfl
    rw [h, hi]
    simp [front, add_comm]

def node (L : Chart s a) (R : Chart t (a + s.leaves.length)) :
    Chart (.node s t) a where
  j := branch (L.one.trans R.zero.symm)
  pl := branch_global _ L.pl R.pl
  zero := by rw [branch_left _ (by norm_num), mul_zero, L.zero]
  one := by
    rw [branch_right _ (by norm_num), mul_one, show (2 : ℝ) - 1 = 1 by norm_num, R.one,
      Tree.leaves_node, Nat.cast_add, add_assoc]
  piece i x := by
    rcases lt_or_ge i.val s.leaves.length with hi | hi
    · rw [leaf_left i hi, Bridge.front_eq, Insert.put, branch_zero, ← Bridge.front_eq, L.piece]
    · have hb := lt_of_lt_of_eq i.isLt (Tree.leaves_node s t)
      have k : i.val - s.leaves.length < t.leaves.length := by omega
      rw [leaf_right i hi k, Bridge.front_eq, Insert.put, branch_one, ← Bridge.front_eq, R.piece]
      change ((a + (s.leaves.length : ℤ) + ((i.val - s.leaves.length : ℕ) : ℤ) : ℤ) : ℝ) +
        value x = _
      rw [Nat.cast_sub hi, add_assoc, add_sub_cancel]

def chart : (t : Tree) → (a : ℤ) → Chart t a
  | .leaf, a => single a
  | .node s t, a => node (chart s a) (chart t (a + s.leaves.length))

theorem Chart.image (C : Chart t a) :
    C.j '' Set.Icc (0 : ℝ) 1 = Set.Icc (a : ℝ) ((a + t.leaves.length : ℤ) : ℝ) := by
  rw [C.j.image_Icc, C.zero, C.one]

theorem Chart.unit_image (C : Chart t a) (i : Fin t.leaves.length) :
    C.j '' Split.cell (Frozen.leaf t i) =
      Set.Icc ((a + i.val : ℤ) : ℝ) (((a + i.val : ℤ) : ℝ) + 1) := by
  have hl := C.piece i Split.low
  have hr := C.piece i Split.high
  rw [Bridge.front_eq, Split.value_low, add_zero] at hl
  rw [Bridge.front_eq, Split.value_put, Split.value_high, mul_one] at hr
  unfold Split.cell
  rw [C.j.image_Icc, hr, ← hl]
  rfl

theorem comb_length (n : ℕ) (hn : 0 < n) : (Tree.comb n).leaves.length = n := by
  have spine (m : ℕ) : (Tree.spine m .leaf).leaves.length = m + 1 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Tree.spine, Tree.leaves_node, ih]
      change 1 + (m + 1) = m + 1 + 1
      omega
  rw [Tree.comb, spine]
  omega

/-! ## A distinguished subtree, with one nonempty buffer on each side -/

def buffered (s t u : Tree) : Tree := .node s (.node t u)

theorem buffered_length (s t u : Tree) :
    (buffered s t u).leaves.length = s.leaves.length + t.leaves.length + u.leaves.length := by
  rw [buffered, Tree.leaves_node, Tree.leaves_node, add_assoc]

theorem chart_left (s t : Tree) (a : ℤ) (x : X) :
    (chart (.node s t) a).j (value (Insert.cons false x)) = (chart s a).j (value x) := by
  rw [chart]
  exact branch_zero ((chart s a).one.trans (chart t (a + s.leaves.length)).zero.symm) x

theorem chart_right (s t : Tree) (a : ℤ) (x : X) :
    (chart (.node s t) a).j (value (Insert.cons true x)) =
      (chart t (a + s.leaves.length)).j (value x) := by
  rw [chart]
  exact branch_one ((chart s a).one.trans (chart t (a + s.leaves.length)).zero.symm) x

theorem buffered_piece (s t u : Tree) (a : ℤ) (x : X) :
    (chart (buffered s t u) a).j (value (front [true, false] x)) =
      (chart t (a + s.leaves.length)).j (value x) := by
  rw [buffered, Bridge.front_eq, Insert.put, Insert.put, Insert.put, chart_right, chart_left]

def oriented (b : Bool) (x : X) : X := if b then x else mirror x

def Chart.read (C : Chart t a) (b : Bool) (x : X) : ℝ := C.j (value (oriented b x))

def mark (b : Bool) := [b, !b]

theorem buffered_read (s t u : Tree) (a : ℤ) (b : Bool) (x : X) :
    (chart (buffered s t u) a).read b (front (mark b) x) =
      (chart t (a + s.leaves.length)).read b x := by
  cases b with
  | true => exact buffered_piece s t u a x
  | false =>
    change (chart (buffered s t u) a).j (value (mirror (front [false, true] x))) = _
    rw [Frozen.mirror_front]
    exact buffered_piece s t u a (mirror x)


theorem Chart.range_read (C : Chart t a) (b : Bool) :
    Set.range (C.read b) = Set.Icc (a : ℝ) ((a + t.leaves.length : ℤ) : ℝ) := by
  rw [← C.image]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨value (oriented b x), Split.value_bounds _, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, rfl⟩ := Split.value_onto hz
    cases b
    · exact ⟨mirror x, by simp [Chart.read, oriented]⟩
    · exact ⟨x, rfl⟩

theorem Chart.read_mem (C : Chart t a) (b : Bool) (x : X) :
    C.read b x ∈ Set.Icc (a : ℝ) ((a + t.leaves.length : ℤ) : ℝ) := by
  rw [← C.range_read b]
  exact Set.mem_range_self x

theorem Chart.read_eq (C : Chart t a) (b : Bool) (x y : X) :
    C.read b x = C.read b y ↔ value x = value y := by
  unfold Chart.read
  rw [C.j.injective.eq_iff]
  cases b <;> simp [oriented, Split.value_mirror]

theorem Chart.read_dyadic (C : Chart t a) (b : Bool) (x : X) :
    C.read b x ∈ dyad ↔ Split.Boundary x := by
  rw [Chart.read, C.pl.preserves, ← Split.dyadic_iff]
  cases b with
  | true => rfl
  | false =>
    change value (mirror x) ∈ dyad ↔ _
    rw [Split.value_mirror]
    constructor
    · intro h
      simpa only [sub_sub_cancel] using dyad.sub_mem dyad.one_mem h
    · exact fun h => dyad.sub_mem dyad.one_mem h

theorem buffered_range (s t u : Tree) (a : ℤ) (b : Bool) :
    Set.range (fun x => (chart (buffered s t u) a).read b (front (mark b) x)) =
      Set.Icc ((a + s.leaves.length : ℤ) : ℝ)
        ((a + s.leaves.length + t.leaves.length : ℤ) : ℝ) := by
  simp only [buffered_read]
  exact (chart t (a + s.leaves.length)).range_read b

/-! ## Realizing the unit actions in stretch coordinates -/

def input (b : Bool) (f : Pair) : Pair := if b then f else reversePair f

def turn (b : Bool) (L : Letter) : Letter := if b then L else Frozen.reverse L

@[simp] theorem input_input (b : Bool) (f : Pair) : input b (input b f) = f := by
  funext c x
  cases b <;> simp [input, reversePair]

@[simp] theorem oriented_oriented (b : Bool) (x : X) : oriented b (oriented b x) = x := by
  cases b <;> simp [oriented]

theorem turn_apply (b : Bool) (L : Letter) (f : Pair) (c : Bool) (x : X) :
    (turn b L).F f c x = oriented b (L.F (input b f) c (oriented b x)) := by
  cases b <;> rfl

theorem maps_apply (G : Grid) (q : Values) (n : ℤ) (x : X) :
    (G.maps q n).val x =
      oriented (G.pos n) ((G.letter n).F (q (G.tile n)).val false (oriented (G.pos n) x)) := by
  unfold Units.Stage.maps
  cases G.pos n <;> rfl

/-- Both directions use the same line chart when the two trees agree. -/
def Models {u : Tree} (C : Chart t a) (D : Chart u a) (b : Bool)
    (A : Letter) (f : Pair) (g : Line) : Prop :=
  ∀ x, D.read b (A.F f false x) = g (C.read b x)

theorem Models.inverse {u : Tree} {C : Chart t a} {D : Chart u a} {b : Bool}
    {A : Letter} {f : Pair} {g : Line} (h : Models C D b A f g) (hf : Insert.Valid f) :
    Models D C b A.inverse f g⁻¹ := by
  intro x
  change C.read b (A.F f true x) = g.symm (D.read b x)
  apply g.injective
  rw [← h (A.F f true x), g.apply_symm_apply]
  exact congrArg (D.read b) ((A.ok.family.valid f hf).undo true x)

theorem Models.both {C : Chart t a} {b : Bool} {A : Letter} {f : Pair} {g : Line}
    (h : Models C C b A f g) (hf : Insert.Valid f) (c : Bool) (x : X) :
    C.read b (A.F f c x) = (if c then g⁻¹ else g) (C.read b x) := by
  cases c
  · exact h x
  · exact h.inverse hf x

/-- The data are indexed by the physical units, from left to right.
The common parameter is supplied in the chosen chart orientation. -/
def Matches {n : ℕ} (a : ℤ) (b : Bool) (L : Fin n → Letter) (f : Pair)
    (d : Units.Data) : Prop :=
  ∀ i x, (L i).F (input b f) false x = (d (a + i.val)).val x

theorem models_of_leaves {u : Tree} (C : Chart t a) (D : Chart u a)
    (e : t.leaves.length = u.leaves.length) (b : Bool)
    (L : Fin t.leaves.length → Letter) (A : Letter)
    (hA : ∀ f (i : Fin t.leaves.length) x, A.F f false (front (Frozen.leaf t i) x) =
      front (Frozen.leaf u (i.cast e)) ((L i).F f false x))
    {f : Pair} {d : Units.Data} (h : Matches a b L f d) :
    Models C D b (turn b A) f (Units.line d) := by
  intro x
  obtain ⟨w, hw, y, hy⟩ := t.cover (oriented b x)
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hw
  have he : oriented b x = front (Frozen.leaf t i) y := by rw [Bridge.front_eq]; exact hy
  rw [Chart.read, Chart.read, turn_apply, oriented_oriented, he, hA, D.piece, C.piece,
    Units.exact_unit, h]
  rfl

/-- A change of tree between the source and target is allowed. -/
theorem join {u : Tree} (C : Chart t a) (D : Chart u a)
    (e : t.leaves.length = u.leaves.length) (b : Bool)
    (L : Fin t.leaves.length → Letter) :
    ∃ A : Letter, ∀ f d, Matches a b L f d → Models C D b A f (Units.line d) := by
  obtain ⟨A, hA, _⟩ := Frozen.join t u e L
  exact ⟨turn b A, fun _ _ h => models_of_leaves C D e b L A hA h⟩

def combine (t : Tree) (b : Bool) (L : Fin t.leaves.length → Letter) : Letter :=
  turn b (Frozen.concat t L)

theorem combine_models (C : Chart t a) (b : Bool) (L : Fin t.leaves.length → Letter)
    {f : Pair} {d : Units.Data} (h : Matches a b L f d) :
    Models C C b (combine t b L) f (Units.line d) :=
  models_of_leaves C C rfl b L (Frozen.concat t L) (fun q => Frozen.concat_in t L q false) h

theorem combine_extra (C : Chart t a) (b : Bool) (L : Fin t.leaves.length → Letter)
    {G : Grid} {q : Values} {f : Pair} (hf : Insert.Valid f) (h : Matches a b L f (G.maps q))
    (c : Bool) (x : X) :
    C.read b ((combine t b L).F f c x) =
      (if c then (G.extra q)⁻¹ else G.extra q) (C.read b x) :=
  (combine_models C b L h).both hf c x

/-! ## A variable tile with the remaining units fixed -/

/-- A frozen unit has the same letter value for every new parameter. -/
def frozen (L : Letter) (q : Parameter) (hq : Insert.perm q.property ∈ Rotations.F) : Letter :=
  Frozen.freeze L q.property (Frozen.finite_pieces (Perfect.good hq).pieces).1
    (Frozen.finite_pieces (Perfect.good hq).pieces).2

theorem frozen_apply (L : Letter) (q : Parameter) (hq : Insert.perm q.property ∈ Rotations.F)
    (f : Pair) : (frozen L q hq).F f = L.F q.val := rfl

variable (G : Grid) (q : Values) (hq : ∀ i, Insert.perm (q i).property ∈ Rotations.F)
    (m : ℤ) (b : Bool)

/-- With a unit in the variable tile, use the actual unit letter.
Otherwise substitute the chosen baseline before reorienting. -/
def atom (n : ℤ) : Letter :=
  turn (G.pos n) (if G.tile n = m then G.letter n
    else frozen (G.letter n) (q (G.tile n)) (hq (G.tile n)))

theorem atom_apply (halign : ∀ n, G.tile n = m → G.pos n = b) (f : Parameter)
    (n : ℤ) (x : X) :
    (atom G q hq m n).F (input b f.val) false x =
      (G.maps (Function.update q m f) n).val x := by
  rw [atom, turn_apply, maps_apply]
  by_cases h : G.tile n = m
  · rw [ite_eq_left h, halign n h, input_input, h, Function.update_self]
  · rw [ite_eq_right h, frozen_apply, Function.update_of_ne h]

def assembly (t : Tree) (a : ℤ) : Letter :=
  combine t b (fun i => atom G q hq m (a + i.val))

/-- Simultaneous identification on the stretch, valid on both binary
addresses at every junction. -/
theorem actual_models (C : Chart t a) (halign : ∀ n, G.tile n = m → G.pos n = b)
    (f : Parameter) :
    Models C C b (assembly G q hq m b t a) f.val
      (G.extra (Function.update q m f)) :=
  combine_models C b _ (fun i => atom_apply G q hq m b halign f (a + i.val))

theorem actual (C : Chart t a) (halign : ∀ n, G.tile n = m → G.pos n = b)
    (f : Pair) (hf : Insert.Valid f) (c : Bool) (x : X) :
    C.read b ((assembly G q hq m b t a).F f c x) =
      (if c then (G.extra (Function.update q m ⟨f, hf⟩))⁻¹
        else G.extra (Function.update q m ⟨f, hf⟩)) (C.read b x) :=
  (actual_models G q hq m b C halign ⟨f, hf⟩).both hf c x

theorem actual_tiling {P : ℤ → Prop} {r R : ℕ} (tiling : Stages.Tiling G P r R)
    (C : Chart t a) (f : Parameter) :
    Models C C (Recurrence.ternary m) (assembly G q hq m (Recurrence.ternary m) t a) f.val
      (G.extra (Function.update q m f)) :=
  actual_models G q hq m _ C (fun n hn => by rw [tiling.direction n, hn]) f

/-! ## Fixed PL factors in the same coordinates -/

theorem Chart.asChart (C : Chart t a) :
    DyadicPL.Chart C.j 0 1 (a : ℝ) ((a + t.leaves.length : ℤ) : ℝ) :=
  ⟨C.pl 0 1, C.zero, C.one⟩

theorem fixed (C : Chart t a) {g : Line}
    (hg : PL g (a : ℝ) ((a + t.leaves.length : ℤ) : ℝ))
    (hs : ∀ y, y ∉ Set.Ioo (a : ℝ) ((a + t.leaves.length : ℤ) : ℝ) → g y = y) :
    ∃ A : Letter, (∀ q r, A.F q = A.F r) ∧ ∀ f, Models C C b A f g := by
  obtain ⟨p, hp, he⟩ := DyadicPL.chart_realization (j := C.j) (k := g) C.pl
    (by rw [C.zero, C.one]; exact hg) (by rw [C.zero, C.one]; exact hs)
  refine ⟨turn b (Frozen.thompson hp), ?_, ?_⟩
  · intro q r
    cases b <;> rfl
  · intro f x
    rw [Chart.read, turn_apply, oriented_oriented, Frozen.thompson_forward,
      Chart.read, ← he, Split.onChart_value]

#print axioms K2179.Stretch.chart
#print axioms K2179.Stretch.buffered_read
#print axioms K2179.Stretch.buffered_range
#print axioms K2179.Stretch.join
#print axioms K2179.Stretch.combine_extra
#print axioms K2179.Stretch.actual
#print axioms K2179.Stretch.actual_tiling
#print axioms K2179.Stretch.fixed

end
end K2179.Stretch
