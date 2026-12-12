import K2179.Stretch
import K2179.Corrections
import K2179.Expand

/-!
# Signed words in a finite stretch

A placed static generator is dyadic PL on every closed unit. It can
therefore be clipped near the endpoints of a longer stretch. The extra
generator uses the true unit letters, with one variable parameter and
arbitrary fixed finite-state parameters having dense prefix patches.
All iterated words use the same binary chart.
-/

namespace K2179.Clipped

open K2179.Charts (Line dyad)
open K2179.DyadicPL (PL Global)
open K2179.Localized (Placed Site Supported region I₀)
open K2179.Sep (front FiniteState DensePatches)
open K2179.Insert (X Pair)
open K2179.Letters (Letter run)
open K2179.Stages (Grid Values Alphabet)
open K2179.Units (Parameter)
open K2179.Stretch (Chart Models)
open K2179.Rotations (Tree)
open Set

noncomputable section

/-! ## Local finiteness of the static PL maps -/

theorem global_of_units {g : ℝ → ℝ}
    (h : ∀ n : ℤ, PL g n (n + 1)) : Global g := by
  have many (n : ℤ) (m : ℕ) : PL g n ((n : ℝ) + m) := by
    induction m with
    | zero =>
      simpa using (h n).restrict (u := (n : ℝ)) (v := (n : ℝ))
        le_rfl (by linarith)
    | succ m ih =>
      rw [Nat.cast_succ, ← add_assoc]
      refine PL.glue (le_add_of_nonneg_right (by positivity)) (by linarith)
        (dyad.add_mem (by simp) (by simp)) ih ?_
      simpa only [Int.cast_add, Int.cast_natCast] using h (n + m)
  intro a b
  obtain ⟨m, hm⟩ := exists_nat_ge (b - (⌊a⌋ : ℝ))
  exact (many ⌊a⌋ m).restrict (Int.floor_le a) (by linarith)

theorem closed_unit {f g : Line} (n : ℤ) (hf : Global f)
    (h : EqOn f g (Ioo (n : ℝ) (n + 1))) : PL g n (n + 1) := by
  apply (hf _ _).congr
  have hc := h.closure f.continuous g.continuous
  rwa [closure_Ioo (by linarith)] at hc

theorem placed_global {C : Set Site} {f g : Line} (h : Placed C I₀ f g)
    (hf : Global f) : Global g := by
  apply global_of_units
  intro n
  by_cases active : ∃ x ∈ Ioo (n : ℝ) (n + 1), x ∈ region C I₀
  · obtain ⟨x, hx, p, hp, t, ht, he⟩ := active
    have loc : (p.1 : ℝ) - 2 < x ∧ x < (p.1 : ℝ) + 2 := by
      change -2 < t ∧ t < 2 at ht
      rw [← he, Localized.chart]
      split <;> constructor <;> linarith [ht.1, ht.2]
    have h₁ : p.1 - 2 < n + 1 := by exact_mod_cast loc.1.trans hx.2
    have h₂ : n < p.1 + 2 := by exact_mod_cast hx.1.trans loc.2
    have lo : (p.1 : ℝ) - 2 ≤ n := by exact_mod_cast (show p.1 - 2 ≤ n by omega)
    have hi : (n : ℝ) + 1 ≤ (p.1 : ℝ) + 2 := by
      exact_mod_cast (show n + 1 ≤ p.1 + 2 by omega)
    apply closed_unit n (Corrections.place_global (c := p.1) (by simp) p.2 hf)
    intro y hy
    have hu : Corrections.unframe p.1 p.2 y ∈ I₀ := by
      change -2 < Corrections.unframe p.1 p.2 y ∧ Corrections.unframe p.1 p.2 y < 2
      unfold Corrections.unframe
      split <;> constructor <;> linarith [hy.1, hy.2]
    have eq := h.inside p hp _ hu
    change g (Corrections.frame p.1 p.2 (Corrections.unframe p.1 p.2 y)) =
      Corrections.place p.1 p.2 f y at eq
    rw [Corrections.frame_unframe] at eq
    exact eq.symm
  · apply closed_unit (f := 1) n (fun _ _ => PL.fixed fun _ _ => rfl)
    intro y hy
    exact (h.outside y fun hr => active ⟨y, hy, hr⟩).symm

theorem generator_global (A : Alphabet) (i : Recurrence.Window A.r × Bool) :
    Global (A.B i) := by
  apply placed_global (A.generators.placed i.1 i.2)
  cases i.2 <;> exact DyadicPL.realF_global _

/-! ## Local extension of a fixed factor -/

variable {t s u : Tree} {a : ℤ} {D : ℝ}

abbrev top (t : Tree) (a : ℤ) := ((a + t.leaves.length : ℤ) : ℝ)

def inner (t : Tree) (a : ℤ) := Icc ((a : ℝ) + 5) (top t a - 5)

theorem clip (C : Chart t a) (b : Bool) {l r : ℝ} {g : Line}
    (hg : PL g l r) (hl : l ∈ dyad) (hr : r ∈ dyad) (hlr : l ≤ r)
    (ha : (a : ℝ) < l) (hz : r < top t a)
    (ha' : (a : ℝ) < g l) (hz' : g r < top t a) :
    ∃ L : Letter, ∀ (f : Pair) (x : X), C.read b x ∈ Icc l r →
      C.read b (L.F f false x) = g (C.read b x) := by
  obtain ⟨k, hk, hs, he⟩ := hg.supported_extension hl hr hlr ha hz ha' hz'
  obtain ⟨L, _, hL⟩ := Stretch.fixed b C (hk _ _) hs
  exact ⟨L, fun f x hx => (hL f x).trans (he hx)⟩

theorem clip_static (C : Chart t a) (b : Bool) (wide : (a : ℝ) + 10 ≤ top t a)
    {g : Line} (hg : Global g) (hd : ∀ x, |g x - x| ≤ 4) :
    ∃ L : Letter, ∀ (f : Pair) (x : X), C.read b x ∈ inner t a →
      C.read b (L.F f false x) = g (C.read b x) := by
  apply clip C b (hg ((a : ℝ) + 5) (top t a - 5))
  · exact dyad.add_mem (by simp) (by norm_num)
  · exact dyad.sub_mem (by simp [top, dyad.add_mem]) (by norm_num)
  · linarith
  · linarith
  · linarith
  · linarith [(abs_le.mp (hd ((a : ℝ) + 5))).1]
  · linarith [(abs_le.mp (hd (top t a - 5))).2]

/-! ## Assignments on units of the stretch -/

def Tame (p : Parameter) : Prop :=
  FiniteState (p.val false) ∧ DensePatches (p.val false)

theorem tame_of_F {p : Parameter} (hp : Insert.perm p.property ∈ Rotations.F) :
    Tame p := Frozen.finite_pieces (Perfect.good hp).pieces

/-- A unit is either given the shared input in the correct direction,
or its parameter is frozen for all choices of input. -/
def UnitData (G : Grid) (b : Bool) (q : Parameter → Values) (n : ℤ) : Prop :=
  (G.pos n = b ∧ ∀ f, q f (G.tile n) = f) ∨
    ∃ p, Tame p ∧ ∀ f, q f (G.tile n) = p

theorem unit_data {G : Grid} {b : Bool} {q : Parameter → Values} {n : ℤ}
    (h : UnitData G b q n) :
    ∃ L : Letter, ∀ (f : Parameter) x,
      L.F (Stretch.input b f.val) false x = (G.maps (q f) n).val x := by
  rcases h with ⟨hb, he⟩ | ⟨p, hp, he⟩
  · refine ⟨Stretch.turn b (G.letter n), ?_⟩
    intro f x
    rw [Stretch.turn_apply, Stretch.input_input, Stretch.maps_apply, hb, he]
  · refine ⟨Stretch.turn (G.pos n) (Frozen.freeze (G.letter n) p.property hp.1 hp.2), ?_⟩
    intro f x
    rw [Stretch.turn_apply, Stretch.maps_apply, he]
    rfl

def Pattern (t : Tree) (a : ℤ) (G : Grid) (b : Bool) (q : Parameter → Values) : Prop :=
  ∀ i : Fin t.leaves.length, UnitData G b q (a + i.val)

theorem extra (C : Chart t a) {G : Grid} {b : Bool} {q : Parameter → Values}
    (h : Pattern t a G b q) :
    ∃ L : Letter, ∀ f : Parameter, Models C C b L f.val (G.extra (q f)) := by
  choose R hR using fun i => unit_data (h i)
  exact ⟨Stretch.combine t b R, fun f => Stretch.combine_models C b R (fun i => hR i f)⟩

theorem update_data {G : Grid} {q : Values} {m : ℤ} {b : Bool}
    (hq : ∀ i, i ≠ m → Tame (q i)) (hb : ∀ n, G.tile n = m → G.pos n = b) (n : ℤ) :
    UnitData G b (fun f => Function.update q m f) n := by
  by_cases he : G.tile n = m
  · exact Or.inl ⟨hb _ he, fun f => by simp [he]⟩
  · exact Or.inr ⟨_, hq _ he, fun _ => Function.update_of_ne he _ _⟩

theorem update_pattern (t : Tree) (a : ℤ) {G : Grid} {q : Values} {m : ℤ} {b : Bool}
    (hq : ∀ i, i ≠ m → Tame (q i)) (hb : ∀ n, G.tile n = m → G.pos n = b) :
    Pattern t a G b (fun f => Function.update q m f) :=
  fun _ => update_data hq hb _

theorem constant_pattern (t : Tree) (a : ℤ) (G : Grid) (b : Bool) {q : Values}
    (hq : ∀ i, Tame (q i)) : Pattern t a G b (fun _ => q) :=
  fun _ => Or.inr ⟨_, hq _, fun _ => rfl⟩

variable {G : Grid} {b : Bool} {q : Parameter → Values}

theorem signed_letters (C : Chart t a) (A : Alphabet) (hq : Pattern t a G b q)
    (wide : (a : ℝ) + 10 ≤ top t a) :
    ∃ L : Fin A.d × Bool → Letter, ∀ i (f : Parameter) (x : X), C.read b x ∈ inner t a →
      C.read b ((L i).F f.val false x) = A.signed G (q f) i (C.read b x) := by
  obtain ⟨E, hE⟩ := extra C hq
  suffices ∀ i : Fin A.d × Bool, ∃ L : Letter, ∀ (f : Parameter) (x : X),
      C.read b x ∈ inner t a →
        C.read b (L.F f.val false x) = A.signed G (q f) i (C.read b x) by
    choose L hL using this
    exact ⟨L, hL⟩
  rintro ⟨i, c⟩
  obtain ⟨i, rfl⟩ := A.index.surjective i
  cases i with
  | none =>
    cases c
    · refine ⟨E.inverse, ?_⟩
      intro f x _
      change _ = (A.tuple G (q f) (A.index none))⁻¹ _
      rw [A.extra]
      exact (hE f).inverse f.property x
    · refine ⟨E, ?_⟩
      intro f x _
      change _ = A.tuple G (q f) (A.index none) _
      rw [A.extra]
      exact hE f x
  | some i =>
    have global := generator_global A i
    have bound := Static.generator_displacement A.generators i
    cases c
    · obtain ⟨L, hL⟩ := clip_static C b wide global.inv (Barriers.inv_displacement bound)
      refine ⟨L, ?_⟩
      intro f x hx
      change _ = (A.tuple G (q f) (A.index (some i)))⁻¹ _
      rw [A.static]
      exact hL f.val x hx
    · obtain ⟨L, hL⟩ := clip_static C b wide global bound
      refine ⟨L, ?_⟩
      intro f x hx
      change _ = A.tuple G (q f) (A.index (some i)) _
      rw [A.static]
      exact hL f.val x hx

/-! ## All powers on trajectories inside the clipped interval -/

theorem run_append (v w : List Letter) {f : Pair} (hf : Insert.Valid f) :
    run (v ++ w) hf = run v hf * run w hf := by
  simp only [run, List.map_append, List.prod_append]

def copies (w : List Letter) : ℕ → List Letter
  | 0 => []
  | n+1 => w ++ copies w n

section Trace
variable {α : Type} {L : α → Letter} {F : α → Line} {read : X → ℝ}
    {S : Set ℝ} {f : Parameter}

theorem run_along
    (matchL : ∀ i x, read x ∈ S → read ((L i).F f.val false x) = F i (read x))
    (w : List α) (x : X) (h : Barriers.Inside F w (read x) S) :
    read (run (w.map L) f.property x) = Barriers.eval F w (read x) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have hx : read (run (w.map L) f.property x) ∈ S := by
      rw [ih h.tail]
      exact h.tail.finish
    change read ((L i).F f.val false (run (w.map L) f.property x)) =
      F i (Barriers.eval F w (read x))
    rw [matchL i _ hx, ih h.tail]

theorem power_along
    (matchL : ∀ i x, read x ∈ S → read ((L i).F f.val false x) = F i (read x))
    (w : List α) (n : ℕ) (x : X) (h : Barriers.TraceIn F w (read x) S) :
    read (run (copies (w.map L) n) f.property x) = (Barriers.eval F w ^ n) (read x) := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    have hh : Barriers.Inside F w (read (run (copies (w.map L) n) f.property x)) S := by
      rw [ih]
      simpa only [zpow_natCast] using h (n : ℤ)
    rw [copies, run_append, Equiv.Perm.mul_apply, run_along matchL w _ hh, ih, pow_succ']
    rfl

end Trace

theorem power (C : Chart t a) (A : Alphabet) (hq : Pattern t a G b q)
    (wide : (a : ℝ) + 10 ≤ top t a) (w : K2179.Word A.d) (n : ℕ) :
    ∃ W : List Letter, ∀ (f : Parameter) (x : X),
      Barriers.TraceIn (A.signed G (q f)) w (C.read b x) (inner t a) →
      C.read b (run W f.property x) =
        (Barriers.eval (A.signed G (q f)) w ^ n) (C.read b x) := by
  obtain ⟨L, hL⟩ := signed_letters C A hq wide
  exact ⟨copies (w.map L) n, fun f x h => power_along (f := f) (read := C.read b)
    (L := L) (fun i => hL i f) w n x h⟩

/-! ## A target subtree in a buffered stretch -/

abbrev left (s : Tree) (a : ℤ) := a + (s.leaves.length : ℤ)
abbrev target (s t : Tree) (a : ℤ) := Icc (left s a : ℝ) (top t (left s a))
abbrev full (s t u : Tree) (a : ℤ) := Stretch.chart (Stretch.buffered s t u) a
abbrev middle (s t : Tree) (a : ℤ) := Stretch.chart t (left s a)

/-- The bound is stated for a complete trace, independent of the chosen power. -/
def Trace (A : Alphabet) (G : Grid) (q : Parameter → Values) (w : K2179.Word A.d)
    (s t : Tree) (a : ℤ) (D : ℝ) : Prop :=
  ∀ (f : Parameter) y, y ∈ target s t a →
    Barriers.TraceIn (A.signed G (q f)) w y {z | |z-y| ≤ D}

structure Room (s u : Tree) (D : ℝ) : Prop where
  nonneg : 0 ≤ D
  before : 3 * D + 10 ≤ (s.leaves.length : ℝ)
  after : 3 * D + 10 ≤ (u.leaves.length : ℝ)

theorem Room.wide (h : Room s u D) (t : Tree) (a : ℤ) :
    (a : ℝ) + 10 ≤ top (Stretch.buffered s t u) a := by
  simp only [top, Stretch.buffered_length]
  push_cast
  linarith [h.before, h.after, h.nonneg, Nat.cast_nonneg (α := ℝ) t.leaves.length]

theorem Room.safe (h : Room s u D) {y z : ℝ} (hy : y ∈ target s t a)
    (hz : |z-y| ≤ D) : z ∈ inner (Stretch.buffered s t u) a := by
  simp only [target, top, left, inner, Stretch.buffered_length, Set.mem_Icc] at hy ⊢
  push_cast at hy ⊢
  obtain ⟨hl, hr⟩ := abs_le.mp hz
  constructor <;> linarith [h.before, h.after, h.nonneg, hy.1, hy.2]

theorem buffered (A : Alphabet) (w : K2179.Word A.d) (n : ℕ)
    (h : Room s u D) (hq : Pattern (Stretch.buffered s t u) a G b q)
    (tr : Trace A G q w s t a D) :
    ∃ W : List Letter, ∀ (f : Parameter) (x : X),
      (full s t u a).read b (run W f.property (front (Stretch.mark b) x)) =
        (Barriers.eval (A.signed G (q f)) w ^ n) ((middle s t a).read b x) := by
  obtain ⟨W, hW⟩ := power (full s t u a) A hq (h.wide t a) w n
  refine ⟨W, ?_⟩
  intro f x
  have eq : (full s t u a).read b (front (Stretch.mark b) x) =
      (middle s t a).read b x := Stretch.buffered_read s t u a b x
  rw [hW, eq]
  rw [eq]
  intro k v r e
  have hy := (middle s t a).read_mem b x
  exact h.safe hy (tr f _ hy k v r e)

/-! ## The fixed postcomposition -/

def Ends (A : Alphabet) (G : Grid) (q : Parameter → Values) (w : K2179.Word A.d)
    (n : ℕ) (J : Line) (s t : Tree) (a : ℤ) : Prop :=
  ∀ f, Barriers.corrected J (Barriers.eval (A.signed G (q f)) w) n (left s a) = left s a ∧
       Barriers.corrected J (Barriers.eval (A.signed G (q f)) w) n (top t (left s a)) =
         top t (left s a)

variable {J : Line}

theorem endpoint {x : ℝ} {g : Line} {n : ℕ}
    (h : Barriers.corrected J g n x = x) : (g ^ n) x = J x := by
  change J.symm ((g ^ n) x) = x at h
  exact (J.apply_symm_apply _).symm.trans (congrArg J h)

theorem Trace.power_mem {A : Alphabet} {w : K2179.Word A.d}
    (tr : Trace A G q w s t a D) (h : Room s u D)
    (f : Parameter) (n : ℕ) {x : ℝ} (hx : x ∈ target s t a) :
    (Barriers.eval (A.signed G (q f)) w ^ n) x ∈ inner (Stretch.buffered s t u) a := by
  apply h.safe hx
  simpa only [zpow_natCast, Set.mem_ofPred_eq] using (tr f x hx (n : ℤ)).start

theorem ordered (s t : Tree) (a : ℤ) : (left s a : ℝ) ≤ top t (left s a) := by
  simp only [top, Int.cast_add, Int.cast_natCast]
  exact le_add_of_nonneg_right (by positivity)

theorem unclip (A : Alphabet) (w : K2179.Word A.d) (n : ℕ) (b : Bool)
    (h : Room s u D) (tr : Trace A G q w s t a D) (hj : Global J)
    (ends : Ends A G q w n J s t a) :
    ∃ L : Letter, ∀ (f : Pair) (x : X),
      (full s t u a).read b x ∈ Icc (J (left s a)) (J (top t (left s a))) →
      (full s t u a).read b (L.F f false x) = J.symm ((full s t u a).read b x) := by
  have ht := ordered s t a
  have ll : (left s a : ℝ) ∈ target s t a := ⟨le_rfl, ht⟩
  have rr : top t (left s a) ∈ target s t a := ⟨ht, le_rfl⟩
  have hl := tr.power_mem h Units.empty n ll
  have hr := tr.power_mem h Units.empty n rr
  rw [endpoint (ends Units.empty).1] at hl
  rw [endpoint (ends Units.empty).2] at hr
  have sl := h.safe (z := (left s a : ℝ)) ll (by simpa using h.nonneg)
  have sr := h.safe (z := top t (left s a)) rr (by simpa using h.nonneg)
  apply clip (full s t u a) b (hj.inverse (J (left s a)) (J (top t (left s a))))
  · exact (hj.preserves _).mpr (by simp [left, dyad.add_mem])
  · exact (hj.preserves _).mpr (by simp [top, dyad.add_mem])
  · exact J.monotone ht
  · linarith [hl.1]
  · linarith [hr.2]
  · rw [J.symm_apply_apply]
    linarith [sl.1]
  · rw [J.symm_apply_apply]
    linarith [sr.2]

/-- Global PL of the correcting map suffices. Only its inverse on the
common output interval needs to be realized on the stretch. -/
theorem corrected (A : Alphabet) (w : K2179.Word A.d) (n : ℕ)
    (h : Room s u D) (hq : Pattern (Stretch.buffered s t u) a G b q)
    (tr : Trace A G q w s t a D) (hj : Global J)
    (ends : Ends A G q w n J s t a) :
    ∃ W : List Letter, ∀ (f : Parameter) (x : X),
      (full s t u a).read b (run W f.property (front (Stretch.mark b) x)) =
        Barriers.corrected J (Barriers.eval (A.signed G (q f)) w) n
          ((middle s t a).read b x) := by
  obtain ⟨W, hW⟩ := buffered A w n h hq tr
  obtain ⟨L, hL⟩ := unclip A w n b h tr hj ends
  refine ⟨L :: W, ?_⟩
  intro f x
  have hx := (middle s t a).read_mem b x
  let g := Barriers.eval (A.signed G (q f)) w ^ n
  have hh : (full s t u a).read b (run W f.property (front (Stretch.mark b) x)) ∈
      Icc (J (left s a)) (J (top t (left s a))) := by
    rw [hW, ← endpoint (ends f).1, ← endpoint (ends f).2]
    exact ⟨g.monotone hx.1, g.monotone hx.2⟩
  change (full s t u a).read b (L.F f.val false (run W f.property (front (Stretch.mark b) x))) =
    J.symm (g ((middle s t a).read b x))
  rw [hL f.val _ hh, hW]


/-! ## Recovering the exact binary restriction -/

theorem run_order (W : List Letter) (f : Parameter) :
    run W f.property ∈ Split.orderPerm := by
  induction W with
  | nil => exact Split.orderPerm.one_mem
  | cons L W ih =>
    exact Split.orderPerm.mul_mem
      (show L.atPair f.property ∈ Split.orderPerm from
        (L.ok.family.valid _ f.property).inc false) ih

theorem inverse_fixed {v : Pair} (h : Insert.Valid v) {x : X}
    (he : v false x = x) (c : Bool) : v c x = x := by
  cases c
  · exact he
  · exact (congrArg (v true) he.symm).trans (h.undo false x)

theorem extract {v : Pair} (hv : Insert.Valid v) (p : Sep.Word)
    (lo : Split.value (v false (front p Split.low)) = Split.value (front p Split.low))
    (hi : Split.value (v false (front p Split.high)) = Split.value (front p Split.high)) :
    ∃ r : Parameter, Sep.Reads (v false) p p (r.val false) := by
  rw [Bridge.front_eq] at lo hi
  have hl := inverse_fixed hv (Split.map_inward_low hv false lo)
  have hr := inverse_fixed hv (Split.map_inward_high hv false hi)
  have inside : ∀ c x, ∃ y, v c (front p x) = front p y := by
    intro c x
    have mem := (Split.maps_cylinder_iff hv c
      (congrArg Split.value (hl c)) (congrArg Split.value (hr c)) (Insert.put p x)).mpr
      (Set.mem_range_self x)
    obtain ⟨y, hy⟩ := mem
    exact ⟨y, by rw [Bridge.front_eq, Bridge.front_eq]; exact hy.symm⟩
  choose r eq using inside
  have valid : Insert.Valid r := by
    apply Split.valid_of_order
    · intro c x
      have undo := hv.undo c (front p x)
      rw [eq, eq] at undo
      exact Sep.front_inj p undo
    · intro c x y h
      have before : Insert.Earlier (front p x) (front p y) := by
        rwa [Bridge.front_eq, Bridge.front_eq, Insert.earlier_put]
      have after := hv.inc c _ _ before
      rwa [eq, eq, Bridge.front_eq, Bridge.front_eq, Insert.earlier_put] at after
  exact ⟨⟨r, valid⟩, eq false⟩

theorem run_extract (W : List Letter) (f : Parameter) (p : Sep.Word)
    (lo : Split.value (run W f.property (front p Split.low)) = Split.value (front p Split.low))
    (hi : Split.value (run W f.property (front p Split.high)) = Split.value (front p Split.high)) :
    ∃ r : Parameter, Sep.Reads (run W f.property) p p (r.val false) :=
  extract (Split.fromPerm_valid ⟨_, run_order W f⟩) p lo hi

theorem read_low (C : Chart t a) (b : Bool) :
    C.read b Split.low = if b then (a : ℝ) else top t a := by
  cases b
  · change C.j (Split.value Split.high) = top t a
    rw [Split.value_high]
    exact C.one
  · change C.j (Split.value Split.low) = (a : ℝ)
    rw [Split.value_low]
    exact C.zero

theorem read_high (C : Chart t a) (b : Bool) :
    C.read b Split.high = if b then top t a else (a : ℝ) := by
  cases b
  · change C.j (Split.value Split.low) = (a : ℝ)
    rw [Split.value_low]
    exact C.zero
  · change C.j (Split.value Split.high) = top t a
    rw [Split.value_high]
    exact C.one


/-- The same word realizes the corrected restriction for every parameter.
Both binary names are handled by choosing the inward addresses at the
two endpoints before stripping the prefix. -/
theorem restrict (A : Alphabet) (w : K2179.Word A.d) (n : ℕ)
    (h : Room s u D) (hq : Pattern (Stretch.buffered s t u) a G b q)
    (tr : Trace A G q w s t a D) (hj : Global J)
    (ends : Ends A G q w n J s t a) :
    ∃ W : List Letter, ∀ f : Parameter, ∃ r : Parameter,
      Sep.Reads (run W f.property) (Stretch.mark b) (Stretch.mark b) (r.val false) ∧
      ∀ x, (middle s t a).read b (r.val false x) =
        Barriers.corrected J (Barriers.eval (A.signed G (q f)) w) n
          ((middle s t a).read b x) := by
  obtain ⟨W, hW⟩ := corrected A w n h hq tr hj ends
  refine ⟨W, ?_⟩
  intro f
  have eq (x : X) : (full s t u a).read b (front (Stretch.mark b) x) =
      (middle s t a).read b x := Stretch.buffered_read s t u a b x
  have end_value (x : X) (hx : x = Split.low ∨ x = Split.high) :
      Split.value (run W f.property (front (Stretch.mark b) x)) =
        Split.value (front (Stretch.mark b) x) := by
    apply ((full s t u a).read_eq b _ _).mp
    rw [hW, eq]
    rcases hx with rfl | rfl
    · rw [read_low]
      split
      · exact (ends f).1
      · exact (ends f).2
    · rw [read_high]
      split
      · exact (ends f).2
      · exact (ends f).1
  obtain ⟨r, hr⟩ := run_extract W f (Stretch.mark b)
    (end_value _ (Or.inl rfl)) (end_value _ (Or.inr rfl))
  refine ⟨r, hr, ?_⟩
  intro x
  rw [← hW, hr x, eq]

/-- Choose the two buffers internally, keeping the prescribed chart for
the target. The parameter assignment may include several units of one
variable tile, as well as fixed controller and baseline parameters. -/
theorem on_tile (A : Alphabet) (w : K2179.Word A.d) (n : ℕ) (t : Tree) (a : ℤ)
    (hd : 0 ≤ D) (hq : ∀ k, UnitData G b q k)
    (tr : ∀ (f : Parameter) y, y ∈ Icc (a : ℝ) (top t a) →
      Barriers.TraceIn (A.signed G (q f)) w y {z | |z-y| ≤ D})
    (hj : Global J)
    (ends : ∀ f, Barriers.corrected J (Barriers.eval (A.signed G (q f)) w) n a = a ∧
      Barriers.corrected J (Barriers.eval (A.signed G (q f)) w) n (top t a) = top t a) :
    ∃ W : List Letter, ∀ f : Parameter, ∃ r : Parameter,
      Sep.Reads (run W f.property) (Stretch.mark b) (Stretch.mark b) (r.val false) ∧
      ∀ x, (Stretch.chart t a).read b (r.val false x) =
        Barriers.corrected J (Barriers.eval (A.signed G (q f)) w) n
          ((Stretch.chart t a).read b x) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * D + 10)
  have pos : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
  let s := Rotations.Tree.comb k
  have wide : 3 * D + 10 ≤ (s.leaves.length : ℝ) := by
    rw [show s.leaves.length = k from Stretch.comb_length k pos]
    exact hk.le
  have h : Room s s D := ⟨hd, wide, wide⟩
  let z := a - (s.leaves.length : ℤ)
  have he : left s z = a := sub_add_cancel _ _
  have data : Pattern (Stretch.buffered s t s) z G b q := fun _ => hq _
  have tr' : Trace A G q w s t z D := by
    unfold Trace target
    rw [he]
    exact tr
  have ends' : Ends A G q w n J s t z := by
    unfold Ends
    rw [he]
    exact ends
  obtain ⟨W, hW⟩ := restrict A w n h data tr' hj ends'
  unfold middle at hW
  rw [he] at hW
  exact ⟨W, hW⟩

theorem on_update (A : Alphabet) (w : K2179.Word A.d) (n : ℕ) (t : Tree) (a m : ℤ)
    {p : Values} (hd : 0 ≤ D) (hp : ∀ i, i ≠ m → Tame (p i))
    (hb : ∀ k, G.tile k = m → G.pos k = b)
    (tr : ∀ (f : Parameter) y, y ∈ Icc (a : ℝ) (top t a) →
      Barriers.TraceIn (A.signed G (Function.update p m f)) w y {z | |z-y| ≤ D})
    (hj : Global J)
    (ends : ∀ f,
      Barriers.corrected J (Barriers.eval (A.signed G (Function.update p m f)) w) n a = a ∧
      Barriers.corrected J (Barriers.eval (A.signed G (Function.update p m f)) w) n
        (top t a) = top t a) :
    ∃ W : List Letter, ∀ f : Parameter, ∃ r : Parameter,
      Sep.Reads (run W f.property) (Stretch.mark b) (Stretch.mark b) (r.val false) ∧
      ∀ x, (Stretch.chart t a).read b (r.val false x) =
        Barriers.corrected J (Barriers.eval (A.signed G (Function.update p m f)) w) n
          ((Stretch.chart t a).read b x) :=
  on_tile A w n t a hd (update_data hp hb) tr hj ends

#print axioms K2179.Clipped.generator_global
#print axioms K2179.Clipped.extra
#print axioms K2179.Clipped.buffered
#print axioms K2179.Clipped.corrected
#print axioms K2179.Clipped.restrict
#print axioms K2179.Clipped.on_tile
#print axioms K2179.Clipped.on_update

end
end K2179.Clipped
