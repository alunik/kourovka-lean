import K2179.ChartExtension
import K2179.Stages
import K2179.Spacing
import K2179.Equivariant

/-!
# Canonical cut corrections in signed coordinates

The interpolation on each side is chosen only from the two normalized
input endpoints and their two normalized images. Thus translating a cut,
or reflecting it while reversing its sign, preserves the entire local rule.
A single pasted correction works for every assignment insulated from the cuts.
-/

namespace K2179.Corrections

open K2179.Charts K2179.DyadicPL Set

noncomputable section

variable {D c d t x z : ℝ} {b e : Bool} {f g : Line}

/-- A true sign reads the physical line from left to right. -/
def frame (c : ℝ) (b : Bool) (t : ℝ) : ℝ := c + if b then t else -t

def unframe (c : ℝ) (b : Bool) (x : ℝ) : ℝ := if b then x - c else c - x

@[simp] theorem frame_unframe (c : ℝ) (b : Bool) (x : ℝ) :
    frame c b (unframe c b x) = x := by
  cases b <;> simp [frame,unframe]

@[simp] theorem unframe_frame (c : ℝ) (b : Bool) (t : ℝ) :
    unframe c b (frame c b t) = t := by
  cases b <;> simp [frame,unframe]

theorem frame_injective (c : ℝ) (b : Bool) : Function.Injective (frame c b) :=
  Function.LeftInverse.injective (unframe_frame c b)

theorem abs_frame (c : ℝ) (b : Bool) (t : ℝ) : |frame c b t - c| = |t| := by
  cases b <;> simp [frame]

theorem abs_unframe (c : ℝ) (b : Bool) (x : ℝ) : |unframe c b x| = |x-c| := by
  cases b <;> simp [unframe,abs_sub_comm]

theorem abs_unframe_sub (c : ℝ) (b : Bool) (x y : ℝ) :
    |unframe c b x - unframe c b y| = |x-y| := by
  cases b
  · change |c-x-(c-y)| = _
    rw [show c-x-(c-y) = y-x by ring,abs_sub_comm]
  · change |x-c-(y-c)| = _
    rw [show x-c-(y-c) = x-y by ring]

theorem frame_mem (hc : c ∈ dyad) (b : Bool) (ht : t ∈ dyad) :
    frame c b t ∈ dyad := by
  cases b
  · exact dyad.add_mem hc (dyad.neg_mem ht)
  · exact dyad.add_mem hc ht

theorem unframe_mem (hc : c ∈ dyad) (b : Bool) (hx : x ∈ dyad) :
    unframe c b x ∈ dyad := by
  cases b
  · exact dyad.sub_mem hc hx
  · exact dyad.sub_mem hx hc

theorem frame_iff (hc : c ∈ dyad) (b : Bool) (t : ℝ) :
    frame c b t ∈ dyad ↔ t ∈ dyad :=
  ⟨fun ht => by simpa using unframe_mem hc b ht, frame_mem hc b⟩

theorem unframe_iff (hc : c ∈ dyad) (b : Bool) (x : ℝ) :
    unframe c b x ∈ dyad ↔ x ∈ dyad :=
  ⟨fun hx => by simpa using frame_mem hc b hx, unframe_mem hc b⟩

def place (c : ℝ) (b : Bool) (g : Line) : Line where
  toFun x := frame c b (g (unframe c b x))
  invFun x := frame c b (g.symm (unframe c b x))
  left_inv x := by simp
  right_inv x := by simp
  map_rel_iff' := by
    intro x y
    change frame c b (g (unframe c b x)) ≤ frame c b (g (unframe c b y)) ↔ x ≤ y
    cases b
    · change c - g (c-x) ≤ c - g (c-y) ↔ x ≤ y
      simp only [sub_le_sub_iff_left,OrderIso.le_iff_le]
    · simp [frame,unframe]

def read (c : ℝ) (b : Bool) (f : Line) : Line where
  toFun t := unframe c b (f (frame c b t))
  invFun t := unframe c b (f.symm (frame c b t))
  left_inv t := by simp
  right_inv t := by simp
  map_rel_iff' := by
    intro x y
    change unframe c b (f (frame c b x)) ≤ unframe c b (f (frame c b y)) ↔ x ≤ y
    cases b
    · change c - f (c-x) ≤ c - f (c-y) ↔ x ≤ y
      simp only [sub_le_sub_iff_left,OrderIso.le_iff_le]
    · simp [frame,unframe]

theorem read_apply (c : ℝ) (b : Bool) (f : Line) (t : ℝ) :
    read c b f t = unframe c b (f (frame c b t)) := rfl

theorem place_apply (c : ℝ) (b : Bool) (g : Line) (x : ℝ) :
    place c b g x = frame c b (g (unframe c b x)) := rfl

theorem place_frame (c : ℝ) (b : Bool) (g : Line) (t : ℝ) :
    place c b g (frame c b t) = frame c b (g t) := by rw [place_apply, unframe_frame]

theorem frame_read (c : ℝ) (b : Bool) (f : Line) (t : ℝ) :
    frame c b (read c b f t) = f (frame c b t) := by rw [read_apply,frame_unframe]

theorem place_preserves (hc : c ∈ dyad) (b : Bool) (hg : ∀ x, g x ∈ dyad ↔ x ∈ dyad)
    (x : ℝ) : place c b g x ∈ dyad ↔ x ∈ dyad := by
  rw [place_apply, frame_iff hc, hg, unframe_iff hc]

theorem read_preserves (hc : c ∈ dyad) (b : Bool) (hf : ∀ x, f x ∈ dyad ↔ x ∈ dyad)
    (t : ℝ) : read c b f t ∈ dyad ↔ t ∈ dyad := by
  rw [read_apply, unframe_iff hc, hf, frame_iff hc]

theorem pl_reflect {a r : ℝ} {p : ℝ → ℝ} (h : PL p a r) (hc : c ∈ dyad) :
    PL (fun x => c - p (c-x)) (c-r) (c-a) := by
  induction h with
  | affine i w hw eq =>
    refine .affine i (c - 2^i*c - w)
      (dyad.sub_mem (dyad.sub_mem hc (dyad.mul_mem (two_pow _) hc)) hw) ?_
    intro x hx
    rw [eq _ ⟨by linarith [hx.2], by linarith [hx.1]⟩]
    ring
  | glue ham hmb hm l r ih₁ ih₂ =>
    exact .glue (sub_le_sub_left hmb _) (sub_le_sub_left ham _) (dyad.sub_mem hc hm) ih₂ ih₁

theorem pl_translate {a r : ℝ} {p : ℝ → ℝ} (h : PL p a r) (hc : c ∈ dyad) :
    PL (fun x => c + p (x-c)) (c+a) (c+r) := by
  induction h with
  | affine i w hw eq =>
    refine .affine i (c - 2^i*c + w)
      (dyad.add_mem (dyad.sub_mem hc (dyad.mul_mem (two_pow _) hc)) hw) ?_
    intro x hx
    rw [eq _ ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    ring
  | glue ham hmb hm l r ih₁ ih₂ =>
    exact .glue (by linarith) (by linarith) (dyad.add_mem hc hm) ih₁ ih₂

theorem place_global (hc : c ∈ dyad) (b : Bool) (hg : Global g) : Global (place c b g) := by
  intro a r
  cases b
  · have h := pl_reflect (hg (c-r) (c-a)) hc
    rw [sub_sub_cancel, sub_sub_cancel] at h
    exact h
  · have h := pl_translate (hg (a-c) (r-c)) hc
    rw [add_sub_cancel, add_sub_cancel] at h
    exact h

/-- The hypotheses needed at one cut. There is no PL hypothesis on the
middle map. Its displacement bound is only needed in the inner segment. -/
structure Data (D c : ℝ) (f : Line) : Prop where
  pos : 0 < D
  radius : D ∈ dyad
  centre : c ∈ dyad
  keeps : ∀ x, f x ∈ dyad ↔ x ∈ dyad
  close : ∀ x, |x-c| ≤ D → |f x - x| < D

theorem Data.normal (h : Data D c f) (b : Bool) : Data D 0 (read c b f) := by
  refine ⟨h.pos,h.radius,dyad.zero_mem,read_preserves h.centre b h.keeps,?_⟩
  intro t ht
  rw [sub_zero] at ht
  have he := abs_unframe_sub c b (f (frame c b t)) (frame c b t)
  rw [unframe_frame] at he
  rw [read_apply,he]
  exact h.close _ (by rw [abs_frame]; exact ht)

/-! ## A fixed interpolation rule in the signed frame -/

/-- One choice function on endpoint quadruples. It has no centre, sign,
iteration count, or ambient word among its arguments. -/
def join (a r u v : ℝ) : Line := by
  classical
  exact if h : ∃ j : Line, TwoPieces j ∧ j a = u ∧ j r = v then h.choose else 1

theorem join_spec {a r u v : ℝ} (ha : a ∈ dyad) (hr : r ∈ dyad)
    (hu : u ∈ dyad) (hv : v ∈ dyad) (har : a < r) (huv : u < v) :
    TwoPieces (join a r u v) ∧ join a r u v a = u ∧ join a r u v r = v := by
  have h := interpolate ha hr hu hv har huv
  rw [join, dite_eq_left h]
  exact h.choose_spec

def left (D : ℝ) (f : Line) := join (-(3*D)) (-D) (-(3*D)) (f (-D))
def right (D : ℝ) (f : Line) := join D (3*D) (f D) (3*D)

theorem left_spec (h : Data D 0 f) :
    TwoPieces (left D f) ∧ left D f (-(3*D)) = -(3*D) ∧ left D f (-D) = f (-D) := by
  have h₃ : -(3*D) ∈ dyad := dyad.neg_mem (dyad.mul_mem (by norm_num) h.radius)
  have hn := dyad.neg_mem h.radius
  have hm := h.close (-D) (by rw [sub_zero,abs_neg,abs_of_pos h.pos])
  exact join_spec h₃ hn h₃ ((h.keeps _).mpr hn)
    (by linarith [h.pos]) (by linarith [h.pos,(abs_lt.mp hm).1])

theorem right_spec (h : Data D 0 f) :
    TwoPieces (right D f) ∧ right D f D = f D ∧ right D f (3*D) = 3*D := by
  have h₃ : 3*D ∈ dyad := dyad.mul_mem (by norm_num) h.radius
  have hm := h.close D (by rw [sub_zero,abs_of_pos h.pos])
  exact join_spec h.radius h₃ ((h.keeps _).mpr h.radius) h₃
    (by linarith [h.pos]) (by linarith [h.pos,(abs_lt.mp hm).2])

structure CoreSpec (D : ℝ) (f k : Line) : Prop where
  inner : ∀ t, |t| ≤ D → k t = f t
  outer : ∀ t, 3*D ≤ |t| → k t = t
  lo : EqOn k (left D f) (Icc (-(3*D)) (-D))
  hi : EqOn k (right D f) (Icc D (3*D))

theorem core_exists (h : Data D 0 f) : ∃ k : Line, CoreSpec D f k := by
  obtain ⟨_,hl,hl'⟩ := left_spec h
  obtain ⟨_,hr',hr⟩ := right_spec h
  obtain ⟨k,mid,off,lo,hi⟩ := Barriers.cut_map
    (c := 0) (f := f) (l := left D f) (r := right D f) h.pos
    (by simpa using hl) (by simpa using hl') (by simpa using hr'.symm) (by simpa using hr)
  simp only [sub_zero,zero_sub,zero_add] at mid off lo hi
  exact ⟨k,mid,off,fun x hx => lo x hx,fun x hx => hi x hx⟩

def core (h : Data D 0 f) := (core_exists h).choose

theorem core_spec (h : Data D 0 f) : CoreSpec D f (core h) := (core_exists h).choose_spec

theorem core_preserves (h : Data D 0 f) (x : ℝ) : core h x ∈ dyad ↔ x ∈ dyad := by
  rcases le_total (3*D) |x| with hx|hx
  · rw [(core_spec h).outer _ hx]
  rcases le_total |x| D with h'|h'
  · rw [(core_spec h).inner _ h']
    exact h.keeps x
  rcases le_abs.mp h' with e|e
  · rw [(core_spec h).hi ⟨e,(abs_le.mp hx).2⟩]
    exact (right_spec h).1.preserves _
  · rw [(core_spec h).lo ⟨(abs_le.mp hx).1,by linarith⟩]
    exact (left_spec h).1.preserves _

theorem core_congr (h : Data D 0 f) (k : Data D 0 g) (he : ∀ t, |t| ≤ D → f t = g t) :
    core h = core k := by
  apply OrderIso.ext
  funext x
  rcases le_total (3*D) |x| with hx|hx
  · rw [(core_spec h).outer _ hx,(core_spec k).outer _ hx]
  rcases le_total |x| D with h'|h'
  · rw [(core_spec h).inner _ h',(core_spec k).inner _ h',he _ h']
  rcases le_abs.mp h' with e|e
  · have hi : x ∈ Icc D (3*D) := ⟨e,(abs_le.mp hx).2⟩
    rw [(core_spec h).hi hi,(core_spec k).hi hi]
    unfold right
    rw [he D (by rw [abs_of_pos h.pos])]
  · have lo : x ∈ Icc (-(3*D)) (-D) := ⟨(abs_le.mp hx).1,by linarith⟩
    rw [(core_spec h).lo lo,(core_spec k).lo lo]
    unfold left
    rw [he (-D) (by rw [abs_neg,abs_of_pos h.pos])]

/-! ## Correction in physical coordinates -/

def Data.K (h : Data D c f) (b : Bool) : Line := place c b (core (h.normal b))

theorem Data.inner (h : Data D c f) (b : Bool) (hx : |x-c| ≤ D) : h.K b x = f x := by
  have hx' : |unframe c b x| ≤ D := by rw [abs_unframe]; exact hx
  rw [Data.K,place_apply,(core_spec (h.normal b)).inner _ hx',frame_read,frame_unframe]

theorem Data.outer (h : Data D c f) (b : Bool) (hx : 3*D ≤ |x-c|) : h.K b x = x := by
  have hx' : 3*D ≤ |unframe c b x| := by rw [abs_unframe]; exact hx
  rw [Data.K,place_apply,(core_spec (h.normal b)).outer _ hx',frame_unframe]

theorem Data.support (h : Data D c f) (b : Bool) :
    Localized.Supported (Ioo (c-3*D) (c+3*D)) (h.K b) := by
  intro x hx
  apply h.outer
  by_contra! hl
  exact hx ⟨by linarith [(abs_lt.mp hl).1], by linarith [(abs_lt.mp hl).2]⟩

theorem Data.preserves (h : Data D c f) (b : Bool) (x : ℝ) : h.K b x ∈ dyad ↔ x ∈ dyad :=
  place_preserves h.centre b (core_preserves (h.normal b)) x

theorem Data.lo (h : Data D c f) (b : Bool) : PL (h.K b) (c-3*D) (c-D) := by
  cases b
  · apply (place_global h.centre false (twoPieces (right_spec (h.normal false)).1) _ _).congr
    intro x hx
    rw [Data.K,place_apply,place_apply,(core_spec (h.normal false)).hi]
    change D ≤ c-x ∧ c-x ≤ 3*D
    exact ⟨by linarith [hx.2],by linarith [hx.1]⟩
  · apply (place_global h.centre true (twoPieces (left_spec (h.normal true)).1) _ _).congr
    intro x hx
    rw [Data.K,place_apply,place_apply,(core_spec (h.normal true)).lo]
    change -(3*D) ≤ x-c ∧ x-c ≤ -D
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem Data.hi (h : Data D c f) (b : Bool) : PL (h.K b) (c+D) (c+3*D) := by
  cases b
  · apply (place_global h.centre false (twoPieces (left_spec (h.normal false)).1) _ _).congr
    intro x hx
    rw [Data.K,place_apply,place_apply,(core_spec (h.normal false)).lo]
    change -(3*D) ≤ c-x ∧ c-x ≤ -D
    exact ⟨by linarith [hx.2],by linarith [hx.1]⟩
  · apply (place_global h.centre true (twoPieces (right_spec (h.normal true)).1) _ _).congr
    intro x hx
    rw [Data.K,place_apply,place_apply,(core_spec (h.normal true)).hi]
    change D ≤ x-c ∧ x-c ≤ 3*D
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem Data.global (h : Data D c f) (b : Bool) (hf : PL f (c-D) (c+D)) : Global (h.K b) := by
  have mid : PL (h.K b) (c-D) (c+D) := hf.congr fun _ hx =>
    (h.inner b (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)).symm
  have h₃ : 3*D ∈ dyad := dyad.mul_mem (by norm_num) h.radius
  have total : PL (h.K b) (c-3*D) (c+3*D) :=
    .glue (by linarith [h.pos]) (by linarith [h.pos]) (dyad.sub_mem h.centre h.radius)
      (h.lo b) (.glue (by linarith [h.pos]) (by linarith [h.pos])
        (dyad.add_mem h.centre h.radius) mid (h.hi b))
  exact total.extend_fixed (by linarith [h.pos]) (dyad.sub_mem h.centre h₃)
    (dyad.add_mem h.centre h₃) (fun _ hx => h.support b _ fun e => hx.not_gt e.1)
    (fun _ hx => h.support b _ fun e => hx.not_gt e.2)

/-- Only equality of the normalized inner maps is needed. The resulting
normalized corrections agree on the whole line. -/
theorem Data.read_eq (h : Data D c f) (k : Data D d g)
    (he : ∀ t, |t| ≤ D → read c b f t = read d e g t) :
    read c b (h.K b) = read d e (k.K e) := by
  have h' := core_congr (h.normal b) (k.normal e) he
  apply OrderIso.ext
  funext t
  rw [read_apply,read_apply,Data.K,Data.K,place_frame,place_frame,unframe_frame,
    unframe_frame,h']

theorem Data.transport (h : Data D c f) (k : Data D d g) {φ : ℝ → ℝ}
    (hs : ∀ t, φ (frame c b t) = frame d e t)
    (he : ∀ x, |x-c| ≤ D → g (φ x) = φ (f x)) (x : ℝ) :
    k.K e (φ x) = φ (h.K b x) := by
  have eq : ∀ t, |t| ≤ D → read c b f t = read d e g t := by
    intro t ht
    apply frame_injective d e
    rw [← hs,frame_read,frame_read,← hs,he _ (by rw [abs_frame]; exact ht)]
  have h' := h.read_eq k eq
  have e' (t : ℝ) : k.K e (φ (frame c b t)) = φ (h.K b (frame c b t)) := by
    rw [hs,← frame_read d e (k.K e),← h',← hs,frame_read]
  simpa only [frame_unframe] using e' (unframe c b x)

theorem Data.translate (h : Data D c f) (k : Data D d g) (hc : d = c+z)
    (hs : e = b) (he : ∀ x, |x-c| ≤ D → g (x+z) = f x+z) (x : ℝ) :
    k.K e (x+z) = h.K b x+z := by
  apply h.transport k (φ := fun y => y+z) _ he
  intro t
  rw [hs,hc]
  unfold frame
  ring

theorem Data.reflect (h : Data D c f) (k : Data D d g) (hc : d = z-c)
    (hs : e = !b) (he : ∀ x, |x-c| ≤ D → g (z-x) = z-f x) (x : ℝ) :
    k.K e (z-x) = z-h.K b x := by
  apply h.transport k (φ := fun y => z-y) _ he
  intro t
  rw [hs,hc]
  cases b <;> simp [frame] <;> ring

/-! ## The PL version used for fixing the cut itself -/

/-- Translate the entire middle segment by the displacement at its centre. -/
def motion (c : ℝ) (f : Line) : Line where
  toFun x := x + (f c - c)
  invFun y := y - (f c - c)
  left_inv x := by simp
  right_inv y := by simp
  map_rel_iff' := by
    intro x y
    change x + (f c - c) ≤ y + (f c - c) ↔ x ≤ y
    simp

theorem Data.motion_global (h : Data D c f) : Global (motion c f) := by
  intro a r
  refine .affine 0 (f c - c) (dyad.sub_mem ((h.keeps _).mpr h.centre) h.centre) ?_
  intro x _
  change x + (f c - c) = _
  simp

theorem Data.point (h : Data D c f) : Data D c (motion c f) := by
  refine ⟨h.pos,h.radius,h.centre,h.motion_global.preserves,?_⟩
  intro x _
  change |x + (f c - c) - x| < D
  rw [add_sub_cancel_left]
  exact h.close _ (by simpa using h.pos.le)

theorem Data.point_global (h : Data D c f) (b : Bool) : Global (h.point.K b) :=
  h.point.global b (h.motion_global _ _)

theorem Data.point_cut (h : Data D c f) (b : Bool) : h.point.K b c = f c := by
  rw [h.point.inner b (by simpa using h.pos.le)]
  change c + (f c - c) = f c
  ring

theorem Data.point_transport (h : Data D c f) (k : Data D d g) {φ : ℝ → ℝ}
    (hs : ∀ t, φ (frame c b t) = frame d e t) (he : g (φ c) = φ (f c)) (x : ℝ) :
    k.point.K e (φ x) = φ (h.point.K b x) := by
  apply h.point.transport k.point hs _ x
  intro y _
  have map (u : ℝ) : φ u = frame d e (unframe c b u) := by
    simpa only [frame_unframe] using hs (unframe c b u)
  have eq : φ c = d := by simpa [frame] using hs 0
  rw [eq,map] at he
  change φ y + (g d - d) = φ (y + (f c - c))
  rw [he,map,map (y + (f c - c))]
  cases b <;> cases e <;> simp [frame,unframe] <;> ring

/-! ## Pasting an arbitrary spaced family -/

variable {ι κ : Type*} {C : ι → ℝ} {E : κ → ℝ} {B : ι → Bool} {G : κ → Bool}

structure Family (D : ℝ) (C : ι → ℝ) (f : Line) : Prop where
  pos : 0 < D
  data : ∀ i, Data D (C i) f
  sep : Barriers.Spaced (fun i => Barriers.around (C i) pos) 0

theorem Family.exists_J (h : Family D C f) (B : ι → Bool) :
    ∃ J : Line, (∀ i x, |x-C i| ≤ 3*D → J x = (h.data i).point.K (B i) x) ∧
      (∀ x, (∀ i, 3*D ≤ |x-C i|) → J x = x) := by
  let T := fun i => Barriers.around (C i) h.pos
  have hl : ∀ i, (h.data i).point.K (B i) (T i).lo = (T i).lo := by
    intro i
    apply (h.data i).point.outer
    exact le_abs.mpr (.inr (by dsimp [T,Barriers.around]; linarith))
  have hr : ∀ i, (h.data i).point.K (B i) (T i).hi = (T i).hi := by
    intro i
    apply (h.data i).point.outer
    exact le_abs.mpr (.inl (by dsimp [T,Barriers.around]; linarith))
  obtain ⟨J,inside,outside⟩ := Barriers.paste h.sep (fun i => (h.data i).point.K (B i)) hl hr
  refine ⟨J,?_,?_⟩
  · intro i x hx
    apply inside i
    change C i - 3*D ≤ x ∧ x ≤ C i + 3*D
    exact ⟨by linarith [(abs_le.mp hx).1],by linarith [(abs_le.mp hx).2]⟩
  · intro x hx
    by_cases hit : ∃ i, x ∈ (T i).carrier
    · obtain ⟨i,hi⟩ := hit
      exact (inside i x hi).trans ((h.data i).point.outer _ (hx i))
    · exact outside x (fun i e => hit ⟨i,e⟩)

def Family.J (h : Family D C f) (B : ι → Bool) : Line := (h.exists_J B).choose

theorem Family.inside (h : Family D C f) (B : ι → Bool) (i : ι) (hx : |x-C i| ≤ 3*D) :
    h.J B x = (h.data i).point.K (B i) x := (h.exists_J B).choose_spec.1 i _ hx

theorem Family.off (h : Family D C f) (B : ι → Bool) (hx : ∀ i, 3*D ≤ |x-C i|) :
    h.J B x = x := (h.exists_J B).choose_spec.2 _ hx

theorem Family.inner (h : Family D C f) (B : ι → Bool) (i : ι) (hx : |x-C i| ≤ D) :
    h.J B x = x + (f (C i) - C i) :=
  (h.inside B i (by linarith [h.pos] : |x-C i| ≤ 3*D)).trans ((h.data i).point.inner _ hx)

theorem Family.at_cut (h : Family D C f) (B : ι → Bool) (i : ι) :
    h.J B (C i) = f (C i) := by
  rw [h.inner B i (by simpa using h.pos.le)]
  ring

theorem Family.preserves (h : Family D C f) (B : ι → Bool) (x : ℝ) :
    h.J B x ∈ dyad ↔ x ∈ dyad := by
  by_cases hit : ∀ i, 3*D ≤ |x-C i|
  · rw [h.off B hit]
  obtain ⟨i,hi⟩ := not_forall.mp hit
  rw [h.inside B i (le_of_not_ge hi)]
  exact (h.data i).point.preserves _ _

theorem Family.lo (h : Family D C f) (B : ι → Bool) (i : ι) :
    PL (h.J B) (C i - 3*D) (C i - D) := by
  apply ((h.data i).point.lo (B i)).congr
  intro x hx
  exact (h.inside B i (abs_le.mpr
    ⟨by linarith [hx.1],by linarith [hx.2,h.pos]⟩ : |x-C i| ≤ 3*D)).symm

theorem Family.hi (h : Family D C f) (B : ι → Bool) (i : ι) :
    PL (h.J B) (C i + D) (C i + 3*D) := by
  apply ((h.data i).point.hi (B i)).congr
  intro x hx
  exact (h.inside B i (abs_le.mpr
    ⟨by linarith [hx.1,h.pos],by linarith [hx.2]⟩ : |x-C i| ≤ 3*D)).symm

theorem Family.bound (h : Family D C f) (B : ι → Bool) (x : ℝ) :
    |h.J B x - x| ≤ 6*D := by
  by_cases hit : ∀ i, 3*D ≤ |x-C i|
  · rw [h.off B hit,sub_self,abs_zero]
    linarith [h.pos]
  obtain ⟨i,hi⟩ := not_forall.mp hit
  have hx := abs_lt.mp (lt_of_not_ge hi)
  have l := (h.data i).point.support (B i) (C i-3*D) (by simp)
  have r := (h.data i).point.support (B i) (C i+3*D) (by simp)
  have hl := ((h.data i).point.K (B i)).monotone (show C i-3*D ≤ x by linarith [hx.1])
  have hr := ((h.data i).point.K (B i)).monotone (show x ≤ C i+3*D by linarith [hx.2])
  rw [h.inside B i (le_of_not_ge hi),abs_le]
  constructor <;> linarith [hx.1,hx.2]

/-- A comparison on a window only needs matching cuts whose correction
windows touch the point, in both directions. -/
theorem Family.transport (h : Family D C f) (k : Family D E g) {φ : ℝ → ℝ}
    (forward : ∀ i, |x-C i| ≤ 3*D → ∃ j, (∀ t, φ (frame (C i) (B i) t) =
      frame (E j) (G j) t) ∧ g (φ (C i)) = φ (f (C i)))
    (back : ∀ j, |φ x-E j| ≤ 3*D → ∃ i, |x-C i| ≤ 3*D) :
    k.J G (φ x) = φ (h.J B x) := by
  by_cases hit : ∃ i, |x-C i| ≤ 3*D
  · obtain ⟨i,hi⟩ := hit
    obtain ⟨j,hs,he⟩ := forward i hi
    have hj : |φ x-E j| ≤ 3*D := by
      have e := hs (unframe (C i) (B i) x)
      rw [frame_unframe] at e
      rw [e,abs_frame,abs_unframe]
      exact hi
    rw [h.inside B i hi,k.inside G j hj]
    exact (h.data i).point_transport (k.data j) hs he _
  · have hl : ∀ i, 3*D ≤ |x-C i| :=
      fun i => le_of_not_ge fun hi => hit ⟨i,hi⟩
    have hr : ∀ j, 3*D ≤ |φ x-E j| :=
      fun j => le_of_not_ge fun hj => hit (back j hj)
    rw [h.off B hl,k.off G hr]

section Powers

variable {α P τ : Type*} {T : τ → Barriers.Tile} {A : (τ → P) → α → Line}
  {w : List α} {base : τ → P} {M H L : ℝ} {n : ℕ}

theorem of_setup (u : Barriers.Setup T A w base M H L D) (n : ℕ)
    (hd : D ∈ dyad) (hc : ∀ i, C i ∈ dyad)
    (sep : Barriers.Spaced (fun i => Barriers.around (C i) u.radius_pos) 0)
    (letters : ∀ i ∈ w, ∀ y, A base i y ∈ dyad ↔ y ∈ dyad) :
    Family D C (Barriers.eval (A base) w ^ n) :=
  ⟨u.radius_pos,fun i => ⟨u.radius_pos,hd,hc i,Barriers.power_preserves
    (Barriers.word_preserves (S := (dyad : Set ℝ)) (F := A base) (w := w) letters) n,
    fun x _ => u.orbit base x n⟩,sep⟩

theorem Family.corrected_fixed (h : Family D C (Barriers.eval (A base) w ^ n))
    (B : ι → Bool) (u : Barriers.Setup T A w base M H L D)
    (far : ∀ j i, ∀ y ∈ (T i).carrier, 2*D < |y-C j|) (s : τ → P)
    (j : ι) :
    Barriers.corrected (h.J B) (Barriers.eval (A s) w) n (C j) = C j := by
  have hx : |C j - C j| ≤ D := by simpa using h.pos.le
  have he := (u.at_cut (far j) hx s base).natPower n
  change (h.J B).symm ((Barriers.eval (A s) w ^ n) (C j)) = _
  rw [he,← h.at_cut B j,OrderIso.symm_apply_apply]

end Powers

/-! ## Finite recognition on the actual cut grid -/

open K2179.Recurrence K2179.Spacing

variable {P : ℤ → Prop} {M : ℝ} {N r : ℕ} {a m : ℤ}

/-- A single comparison on the doubled inner radius covers all powers.
Only the motion of the trajectory starting at the source is used. -/
theorem power_rule (hf : Baseline.RuleAt ternary f (2*D) r)
    (hd : ∀ x, ∀ n : ℕ, |(f^n) x-x| < D) (n : ℕ) :
    Baseline.RuleAt ternary (f^n) D r := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact fun _ _ _ _ => ⟨fun _ => rfl,fun _ => rfl⟩
  | succ n ih =>
    intro a m x hx
    have hy := (abs_sub_le ((f^n) x) x ((a : ℝ)/2)).trans (add_le_add (hd x n).le hx)
    obtain ⟨ht,hr⟩ := hf a m ((f^n) x) (by linarith)
    obtain ⟨et,er⟩ := ih a m x hx
    rw [pow_succ']
    constructor
    · intro e
      change f ((f^n) _) = f ((f^n) x) + _
      rw [et e,ht e]
    · intro e
      change f ((f^n) _) = _ - f ((f^n) x)
      rw [er e,hr e]

def signs (S : Selection P D) (i : S.Cut) : Bool := ternary i.val

variable (S : Selection P D)

theorem cut_offset (hN : 2*M + 6*D ≤ (N : ℝ)) (hx : |x - (a : ℝ)/2| ≤ M)
    (i : S.Cut) (hi : |x - S.cut i| ≤ 3*D) : (i.val-a).natAbs ≤ N := by
  change |x - (i.val : ℝ)/2| ≤ 3*D at hi
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  obtain ⟨hi₁,hi₂⟩ := abs_le.mp hi
  have lo : -(N : ℤ) ≤ i.val-a := by
    exact_mod_cast (show -(N : ℝ) ≤ (i.val : ℝ) - a by linarith)
  have up : i.val-a ≤ (N : ℤ) := by
    exact_mod_cast (show (i.val : ℝ) - a ≤ (N : ℝ) by linarith)
  omega

theorem cut_direct (hN : 2*M + 6*D ≤ (N : ℝ)) (hx : |x - (a : ℝ)/2| ≤ M)
    (hs : Straight ternary (max S.s r + N) a m)
    (i : S.Cut) (hi : |x - S.cut i| ≤ 3*D) :
    ∃ j : S.Cut, S.cut j = S.cut i + ((m : ℝ) - a)/2 ∧ signs S j = signs S i ∧
      Straight ternary r i.val j.val := by
  have hd := cut_offset S hN hx i hi
  have hp := hs.1
  let z := m + (i.val-a)
  have e : Straight ternary (max S.s r) i.val z := by
    refine ⟨by unfold z; omega, ?_⟩
    intro u hu
    have h := hs.2 (i.val-a+u) (by omega)
    rw [show a+(i.val-a+u) = i.val+u by omega,show m+(i.val-a+u) = z+u by unfold z; omega] at h
    exact h
  have hz : S.Q z := (S.cuts.rule _ _ (.inl ⟨e.1,fun _ hu => e.2 _ (by omega)⟩)).mp i.property
  refine ⟨⟨z,hz⟩,?_,e.center.symm,⟨e.1,fun _ hu => e.2 _ (by omega)⟩⟩
  change (z : ℝ)/2 = (i.val : ℝ)/2 + _
  unfold z
  push_cast
  ring

theorem cut_reverse (hN : 2*M + 6*D ≤ (N : ℝ)) (hx : |x - (a : ℝ)/2| ≤ M)
    (hs : Reversed ternary (max S.s r + N) a m)
    (i : S.Cut) (hi : |x - S.cut i| ≤ 3*D) :
    ∃ j : S.Cut, S.cut j = ((m : ℝ) + a)/2 - S.cut i ∧ signs S j = !(signs S i) ∧
      Reversed ternary r i.val j.val := by
  have hd := cut_offset S hN hx i hi
  have hp := hs.1
  let z := m - (i.val-a)
  have e : Reversed ternary (max S.s r) i.val z := by
    refine ⟨by unfold z; omega, ?_⟩
    intro u hu
    have h := hs.2 (i.val-a+u) (by omega)
    rw [show a+(i.val-a+u) = i.val+u by omega,show m-(i.val-a+u) = z-u by unfold z; omega] at h
    exact h
  have hz : S.Q z := (S.cuts.rule _ _ (.inr ⟨e.1,fun _ hu => e.2 _ (by omega)⟩)).mp i.property
  refine ⟨⟨z,hz⟩,?_,?_,⟨e.1,fun _ hu => e.2 _ (by omega)⟩⟩
  · change (z : ℝ)/2 = _ - (i.val : ℝ)/2
    unfold z
    push_cast
    ring
  · change ternary z = !(ternary i.val)
    rw [e.center,Bool.not_not]

/-- The inspection radius is the larger of the cut and word radii, with
room for an offset to any cut whose correction can affect a tested point. -/
theorem selection_rule (h : Family D S.cut f) (hf : Baseline.RuleAt ternary f D r)
    (hN : 2*M + 6*D ≤ (N : ℝ)) :
    Baseline.RuleAt ternary (h.J (signs S)) M (max S.s r + N) := by
  intro a m x hx
  constructor
  · intro hs
    apply h.transport h (φ := fun y => y + ((m : ℝ)-a)/2)
    · intro i hi
      obtain ⟨j,hj,hb,he⟩ := cut_direct S hN hx hs i hi
      refine ⟨j,?_,?_⟩
      · intro t
        rw [hj,hb]
        unfold frame
        ring
      · have hy : |S.cut i - (i.val : ℝ)/2| ≤ D := by
          change |S.cut i - S.cut i| ≤ D
          simpa using h.pos.le
        have e := (hf _ _ _ hy).1 he
        have z : ((j.val : ℝ)-i.val)/2 = ((m : ℝ)-a)/2 := by
          change (j.val : ℝ)/2 = (i.val : ℝ)/2 + _ at hj
          linarith
        rw [z] at e
        exact e
    · intro j hj
      have hx' : |x + ((m : ℝ)-a)/2 - (m : ℝ)/2| ≤ M := by
        rw [show x + ((m : ℝ)-a)/2 - (m : ℝ)/2 = x-(a : ℝ)/2 by ring]
        exact hx
      have h' : Straight ternary (max S.s r + N) m a :=
        ⟨hs.1.symm,fun _ hi => (hs.2 _ hi).symm⟩
      obtain ⟨i,hi,_⟩ := cut_direct S hN hx' h' j hj
      refine ⟨i,?_⟩
      rw [hi,show x-(S.cut j + ((a : ℝ)-m)/2) = x + ((m : ℝ)-a)/2 - S.cut j by ring]
      exact hj
  · intro hs
    apply h.transport h (φ := fun y => ((m : ℝ)+a)/2-y)
    · intro i hi
      obtain ⟨j,hj,hb,he⟩ := cut_reverse S hN hx hs i hi
      refine ⟨j,?_,?_⟩
      · intro t
        rw [hj,hb]
        cases e : signs S i <;> simp [frame] <;> ring
      · have hy : |S.cut i - (i.val : ℝ)/2| ≤ D := by
          change |S.cut i - S.cut i| ≤ D
          simpa using h.pos.le
        have e := (hf _ _ _ hy).2 he
        have z : ((j.val : ℝ)+i.val)/2 = ((m : ℝ)+a)/2 := by
          change (j.val : ℝ)/2 = _ - (i.val : ℝ)/2 at hj
          linarith
        rw [z] at e
        exact e
    · intro j hj
      have hx' : |((m : ℝ)+a)/2 - x - (m : ℝ)/2| ≤ M := by
        rw [show ((m : ℝ)+a)/2 - x - (m : ℝ)/2 = -(x-(a : ℝ)/2) by ring,abs_neg]
        exact hx
      have h' : Reversed ternary (max S.s r + N) m a := by
        refine ⟨hs.1.symm,?_⟩
        intro i hi
        have e := hs.2 (-i) (by omega)
        rw [show a + -i = a-i by omega,show m - -i = m+i by omega] at e
        rw [e,Bool.not_not]
      obtain ⟨i,hi,_⟩ := cut_reverse S hN hx' h' j hj
      refine ⟨i,?_⟩
      rw [hi,show x-(((a : ℝ)+m)/2 - S.cut j) = -(((m : ℝ)+a)/2-x-S.cut j) by ring,abs_neg]
      exact hj

/-- The same radius handles all exponents. -/
theorem selection_powers (h : ∀ n : ℕ, Family D S.cut (f^n))
    (hf : Baseline.RuleAt ternary f (2*D) r) (hd : ∀ x, ∀ n : ℕ, |(f^n) x-x| < D)
    (hN : 2*M + 6*D ≤ (N : ℝ)) (n : ℕ) :
    Baseline.RuleAt ternary ((h n).J (signs S)) M (max S.s r + N) :=
  selection_rule S (h n) (power_rule hf hd n) hN

/-! ## Local finiteness of the pasted PL map -/

theorem middle_glue {a b u v : ℝ} {p : ℝ → ℝ} (hu : u ∈ dyad) (hv : v ∈ dyad)
    (huv : u ≤ v) (hm : PL p u v)
    (hl : a ≤ u → PL p a u) (hr : v ≤ b → PL p v b) : PL p a b := by
  have l : PL p (min a u) v := by
    rcases le_total a u with h|h
    · rw [min_eq_left h]
      exact .glue h huv hu (hl h) hm
    · rw [min_eq_right h]
      exact hm
  have e : PL p (min a u) (max v b) := by
    rcases le_total v b with h|h
    · rw [max_eq_right h]
      exact .glue ((min_le_right a u).trans huv) h hv l (hr h)
    · rw [max_eq_left h]
      exact l
  exact e.restrict (min_le_left _ _) (le_max_right _ _)

theorem Family.whole (h : Family D C f) (B : ι → Bool) (i : ι) :
    PL (h.J B) (C i - 3*D) (C i + 3*D) := by
  apply ((h.data i).point_global (B i) _ _).congr
  intro x hx
  exact (h.inside B i (abs_le.mpr
    ⟨by linarith [hx.1], by linarith [hx.2]⟩ : |x-C i| ≤ 3*D)).symm

theorem Family.separated (h : Family D C f) (i j : ι) (hne : i ≠ j) :
    C i + 6*D < C j ∨ C j + 6*D < C i := by
  have e := h.sep i j hne
  change C i + 3*D + 0 < C j - 3*D ∨ C j + 3*D + 0 < C i - 3*D at e
  exact e.imp (fun _ => by linarith) (fun _ => by linarith)

/-- A bound on the span of the centres whose open correction supports
touch the interval is a decreasing induction parameter. -/
theorem Family.local_pl (h : Family D C f) (B : ι → Bool) (n : ℕ) {a b u v : ℝ}
    (hn : v-u < (n : ℝ) * (6*D))
    (hit : ∀ i, ∀ x ∈ Icc a b, |x-C i| < 3*D → C i ∈ Icc u v) :
    PL (h.J B) a b := by
  induction n generalizing a b u v with
  | zero =>
    apply PL.fixed
    intro x hx
    apply h.off B
    intro i
    by_contra! he
    have e := hit i x hx he
    norm_num at hn
    linarith [e.1,e.2]
  | succ n ih =>
    by_cases hx : ∃ i, ∃ x ∈ Icc a b, |x-C i| < 3*D
    · obtain ⟨i,x,hx,hi⟩ := hx
      have he := hit i x hx hi
      have h₃ : 3*D ∈ dyad := dyad.mul_mem (by norm_num) (h.data i).radius
      have hc := (h.data i).centre
      rw [Nat.cast_succ] at hn
      apply middle_glue (dyad.sub_mem hc h₃) (dyad.add_mem hc h₃)
        (by linarith [h.pos]) (h.whole B i)
      · intro _
        apply ih (u := u) (v := C i - 6*D) (by linarith [he.2])
        intro j y hy hj
        have hy' : y ∈ Icc a b :=
          ⟨hy.1,by linarith [hy.2,hx.2,(abs_lt.mp hi).1]⟩
        have hji : C j < C i := by linarith [hy.2,(abs_lt.mp hj).1]
        have hne : j ≠ i := fun e => hji.ne (congrArg C e)
        refine ⟨(hit j y hy' hj).1,?_⟩
        rcases h.separated j i hne with h'|h' <;> linarith [h.pos]
      · intro _
        apply ih (u := C i + 6*D) (v := v) (by linarith [he.1])
        intro j y hy hj
        have hy' : y ∈ Icc a b :=
          ⟨by linarith [hy.1,hx.1,(abs_lt.mp hi).2],hy.2⟩
        have hij : C i < C j := by linarith [hy.1,(abs_lt.mp hj).2]
        have hne : i ≠ j := fun e => hij.ne (congrArg C e)
        refine ⟨?_,(hit j y hy' hj).2⟩
        rcases h.separated i j hne with h'|h' <;> linarith [h.pos]
    · exact .fixed fun x hu => h.off B fun i =>
        le_of_not_gt fun hi => hx ⟨i,x,hu,hi⟩

theorem Family.global (h : Family D C f) (B : ι → Bool) : Global (h.J B) := by
  intro a b
  have hd : 0 < 6*D := by linarith [h.pos]
  obtain ⟨n, hn⟩ := exists_nat_gt ((b+3*D-(a-3*D))/(6*D))
  apply h.local_pl B n ((div_lt_iff₀ hd).mp hn)
  intro i x hx hi
  exact ⟨by linarith [hx.1,(abs_lt.mp hi).2],by linarith [hx.2,(abs_lt.mp hi).1]⟩

#print axioms Data.read_eq
#print axioms Data.point_global
#print axioms Data.point_transport
#print axioms Family.at_cut
#print axioms Family.off
#print axioms Family.preserves
#print axioms Family.corrected_fixed
#print axioms selection_powers
#print axioms Family.global

end

end K2179.Corrections
