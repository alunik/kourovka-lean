import K1715.Tests
import K1715.Words

/-!
Sparse input and inverse certificates are finite lists. The computable interface is
`active`, `letter`, `level`, `factor` and `generator`. Only their interpretation in
the abstract automorphism group needs noncomputable operations.
-/

namespace K1715
open Machine
variable {n : ℕ} {f : Raw n}

/-- The first paired input representing a group element. -/
def index (x : Machine f) : ℕ := Nat.find (surj_enum f x)

@[simp] theorem enum_index (x : Machine f) : enumerate f (index x) = x :=
  Nat.find_spec (surj_enum f x)

/-- The allowed indices, without repetitions. -/
def active (f : Raw n) (s : ℕ) : Bool := (tests f).emit (enumerate f) s

/-- The pair of lists of images at this index, if active. -/
def letter (f : Raw n) (s : ℕ) : Option (Vec n × Vec n) :=
  if active f s then some (pairs n s) else none

def level (f : Raw n) (s : ℕ) : ℕ := (tests f).level (enumerate f s)

/-- Factor an element of the certificate group into active indices. -/
def normal (x : Machine f) : List ℕ :=
  ((tests f).word (enumerate f) (index x)).map index

/-- Check a supplied pair and give the ordered word, or reject it. -/
def factor (f : Raw n) (a b : Vec n) : Option (List ℕ) :=
  if validate f a b then some (normal (readPair f a b)) else none

/-- Membership in the generating family, also rejecting invalid inputs. -/
def generator (f : Raw n) (a b : Vec n) : Bool :=
  match factor f a b with
  | some w => decide (w.length = 1)
  | none => false

noncomputable def gen (f : Raw n) (s : ℕ) : Aut n := (enumerate f s).realize

def Ordered (f : Raw n) (w : List ℕ) : Prop :=
  (∀ s ∈ w, active f s = true) ∧ w.Pairwise (fun i j => level f i < level f j)

theorem active_mem {s : ℕ} (hs : active f s = true) :
    enumerate f s ∈ (tests f).D (enumerate f) :=
  (tests f).emit_mem (enumerate f) s hs

theorem active_index {x : Machine f} (h : x ∈ (tests f).D (enumerate f)) :
    active f (index x) = true := by
  unfold active Tests.emit
  rw [decide_eq_true_eq, ← Tests.mem_iff, enum_index]
  exact ⟨h, fun i => Nat.find_min (surj_enum f x) i.isLt⟩

theorem index_active {s : ℕ} (h : active f s = true) : index (enumerate f s) = s :=
  (((tests f).emits_iff (enumerate f) (surj_enum f) _).mp (active_mem h)).unique
    ⟨active_index (active_mem h), enum_index _⟩ ⟨h, rfl⟩

theorem active_ne {s : ℕ} (h : active f s = true) : enumerate f s ≠ 1 :=
  ((tests f).good (enumerate f)).1 _ (active_mem h)

theorem letter_spec (f : Raw n) (s : ℕ) (a b : Vec n) :
    letter f s = some (a,b) ↔ active f s = true ∧ pairs n s = (a,b) ∧ Witness f a b (gen f s) := by
  by_cases h : active f s = true
  · rw [letter, ite_eq_left h, Option.some.injEq]
    refine ⟨fun e => ⟨h, e, ?_⟩, fun r => r.2.1⟩
    have ne := active_ne h
    unfold gen
    unfold enumerate at ne ⊢
    rw [e] at ne ⊢
    change readPair f a b ≠ 1 at ne
    change Witness f a b (readPair f a b).realize
    unfold readPair at ne ⊢
    split
    · rename_i ok
      exact Cert.spec ⟨a, b, (validate_iff f a b).mp ok⟩
    · rename_i nh
      rw [dite_eq_right nh] at ne
      exact (ne rfl).elim
  · simp [letter, h]

theorem normal_spec (x : Machine f) :
    Ordered f (normal x) ∧ ((normal x).map (enumerate f)).prod = x := by
  have h := (tests f).legal (enumerate f) (index x)
  unfold normal
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro s hs
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hs
    exact active_index (h.1 y hy)
  · simpa only [List.pairwise_map, level, enum_index] using h.2
  · simp only [List.map_map, Function.comp_def, enum_index]
    change (List.map id _).prod = _
    rw [List.map_id, Tests.prod, enum_index]

theorem transport {w : List ℕ} (h : Ordered f w) :
    (tests f).Legal ((tests f).D (enumerate f)) (w.map (enumerate f)) := by
  refine ⟨?_, List.pairwise_map.mpr h.2⟩
  intro x hx
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  exact active_mem (h.1 s hs)

theorem recover {w : List ℕ} (h : Ordered f w) :
    (w.map (enumerate f)).map index = w := by
  rw [List.map_map]
  exact (List.map_congr_left (g := id) (fun s hs => index_active (h.1 s hs))).trans (List.map_id _)

theorem prod_gen (f : Raw n) (w : List ℕ) :
    (w.map (gen f)).prod = (w.map (enumerate f)).prod.realize := by
  induction w with
  | nil => simp
  | cons s w ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons,
      List.prod_cons, realize_mul]; rfl

theorem normal_unique {w : List ℕ} (x : Machine f) (h : Ordered f w)
    (hp : (w.map (gen f)).prod = x.realize) : w = normal x := by
  rw [prod_gen] at hp
  have hs := normal_spec x
  have e := (tests f).unique (enumerate f) (transport h) (transport hs.1)
    ((Machine.injective hp).trans hs.2.symm)
  rw [← recover h, e, recover hs.1]

theorem normal_prod (x : Machine f) : ((normal x).map (gen f)).prod = x.realize := by
  rw [prod_gen, (normal_spec x).2]

theorem factor_spec (f : Raw n) (a b : Vec n) (w : List ℕ) :
    factor f a b = some w ↔ Ordered f w ∧ Witness f a b (w.map (gen f)).prod := by
  unfold factor
  split
  · rename_i h
    obtain ⟨g, hg⟩ := (validate_iff f a b).mp h
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨(normal_spec _).1, by rw [normal_prod, read_ok hg]; exact hg⟩
    · rintro ⟨hw, hwg⟩
      exact (normal_unique _ hw (read_ok hwg).symm).symm
  · rename_i h
    exact iff_of_false (by simp) (fun r => h ((validate_iff f a b).mpr ⟨_, r.2⟩))

theorem generator_spec (f : Raw n) (a b : Vec n) :
    generator f a b = true ↔ ∃ s, active f s = true ∧ Witness f a b (gen f s) := by
  have single : generator f a b = true ↔ ∃ s, factor f a b = some [s] := by
    unfold generator
    cases h : factor f a b <;> simp [List.length_eq_one_iff]
  simp only [single, factor_spec, Ordered, List.mem_singleton, List.pairwise_singleton,
    and_true, List.map_singleton, List.prod_singleton, forall_eq]

theorem fixed_iff (f : Raw n) (g : Aut n) :
    g (denote f) = denote f ↔ ∃! w : List ℕ, Ordered f w ∧ (w.map (gen f)).prod = g := by
  constructor
  · intro h
    obtain ⟨x, rfl⟩ := (range_realize g).mpr h
    exact ⟨normal x, ⟨(normal_spec x).1, normal_prod x⟩, fun _ hw => normal_unique x hw.1 hw.2⟩
  · rintro ⟨w, ⟨_, rfl⟩, _⟩
    rw [prod_gen]
    exact fixed _

theorem tail_spec (b : ℕ) {w : List ℕ} (hw : Ordered f w) :
    (∀ j < b, probe j (w.map (gen f)).prod = id) ↔ ∀ i ∈ w, b ≤ level f i := by
  rw [prod_gen]
  have h := (tests f).tail (enumerate f) b (transport hw)
  simpa only [mem_tests, List.forall_mem_map, level] using h

def stabilizer (p : Poly n) : Subgroup (Aut n) where
  carrier := {g | g p = p}
  one_mem' := RingAut.one_apply _
  mul_mem' {g h} hg hh := by
    change g (h p) = p
    rw [show h p = p from hh]
    exact hg
  inv_mem' {g} hg := by
    change g.symm p = p
    exact (RingEquiv.symm_apply_eq _).mpr (Eq.symm hg)

theorem closure_spec (f : Raw n) (g : Aut n) :
    g (denote f) = denote f ↔ g ∈ Subgroup.closure (gen f '' {s | active f s = true}) := by
  constructor
  · intro h
    obtain ⟨w, ⟨hw, rfl⟩, _⟩ := (fixed_iff f g).mp h
    apply Subgroup.list_prod_mem
    intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    exact Subgroup.subset_closure ⟨s, hw.1 s hs, rfl⟩
  · intro h
    apply (Subgroup.closure_le (stabilizer (denote f))).mpr _ h
    rintro _ ⟨s, _, rfl⟩
    exact fixed (enumerate f s)

theorem active_inj (f : Raw n) : Set.InjOn (enumerate f) {s | active f s = true} := by
  intro i hi j hj e
  exact (index_active hi).symm.trans ((congrArg index e).trans (index_active hj))

theorem rows (f : Raw n) (j : ℕ) : {s | active f s = true ∧ level f s = j}.Finite := by
  have h := (tests f).finite_row_of_label (enumerate f) j
    (fun x => probe j x.realize) (match_tests j)
  refine Set.Finite.of_injOn (f := enumerate f) ?_
    ((active_inj f).mono (fun _ hs => hs.1)) h
  exact fun _ hs => ⟨active_mem hs.1, hs.2⟩

/-- Uniform correctness with the particular algorithms fixed, on every input. -/
theorem run_spec (f : Raw n) :
    (∀ s, active f s = true → gen f s ≠ 1 ∧ gen f s (denote f) = denote f) ∧
    Set.InjOn (gen f) {s | active f s = true} ∧
    (∀ j, {s | active f s = true ∧ level f s = j}.Finite) ∧
    (∀ g : Aut n, g (denote f) = denote f ↔
      g ∈ Subgroup.closure (gen f '' {s | active f s = true})) ∧
    (∀ g : Aut n, g (denote f) = denote f →
      ∃! w : List ℕ, (∀ s ∈ w, active f s = true) ∧
        w.Pairwise (fun i j => level f i < level f j) ∧ (w.map (gen f)).prod = g) := by
  refine ⟨fun s hs => ⟨?_, fixed (enumerate f s)⟩, ?_, rows f, closure_spec f, ?_⟩
  · exact fun h => active_ne hs (Machine.injective (h.trans realize_one.symm))
  · exact fun _ hi _ hj e => active_inj f hi hj (Machine.injective e)
  · intro g hg
    simpa only [Ordered, and_assoc] using (fixed_iff f g).mp hg

/-- The mathematical output of the preceding algorithm in the full ring automorphism group. -/
theorem bardakov :
    ∀ (n : ℕ) (f : MvPolynomial (Fin n) ℤ),
    ∃ (active : ℕ → Bool) (gen : ℕ → RingAut (MvPolynomial (Fin n) ℤ)) (level : ℕ → ℕ),
      (∀ s, active s = true → gen s ≠ 1 ∧ gen s f = f) ∧
      Set.InjOn gen {s | active s = true} ∧
      (∀ j, {s | active s = true ∧ level s = j}.Finite) ∧
      (∀ g : RingAut (MvPolynomial (Fin n) ℤ),
        g f = f ↔ g ∈ Subgroup.closure (gen '' {s | active s = true})) ∧
      (∀ g : RingAut (MvPolynomial (Fin n) ℤ), g f = f →
        ∃! w : List ℕ, (∀ s ∈ w, active s = true) ∧
          w.Pairwise (fun i j => level i < level j) ∧ (w.map gen).prod = g)
  := by
  intro n p
  obtain ⟨f, rfl⟩ := denote_surj n p
  exact ⟨active f, gen f, level f, run_spec f⟩

end K1715
