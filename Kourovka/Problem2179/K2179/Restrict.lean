import K2179.Bridge
import K2179.Postcompose

/-!
# Restriction between two fixed prefix cylinders

If all valid parameters take the first cylinder onto the second, no
request can be a strict ancestor of either input cylinder in its direction.
A shift supported just before the final bit tests this assertion. Thus the
paired restriction satisfies the exact equations even at arbitrary oracles.
-/

namespace K2179.Restrict

open K2179.Sep K2179.Bridge

/-- Delete n leading letters, without requiring that they take any fixed values. -/
def strip (n : ℕ) (x : Bits) : Bits := fun i => x (i + n)

theorem strip_front (u : Word) (x : Bits) : strip u.length (front u x) = x := by
  funext i
  change front u x (i + u.length) = x i
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.length_cons, ← Nat.add_assoc]
    exact ih

theorem finite_front (u : Word) : FiniteState (front u) := by
  refine ⟨{id}, Set.finite_singleton _, ?_⟩
  exact fun p => ⟨id, rfl, u ++ p, fun x => (front_append u p x).symm⟩

theorem finite_strip (n : ℕ) : FiniteState (strip n) := by
  have once : FiniteState (strip 1) := by
    refine ⟨insert (strip 1) {id}, (Set.finite_singleton _).insert _, ?_⟩
    rintro (_ | ⟨b, p⟩)
    · exact ⟨strip 1, Or.inl rfl, [], fun _ => rfl⟩
    · exact ⟨id, Or.inr rfl, p, fun _ => rfl⟩
  induction n with
  | zero => exact finite_front []
  | succ n ih =>
    have eq : strip (n + 1) = strip 1 ∘ strip n := by
      funext x i
      change x (i + (n + 1)) = x (i + 1 + n)
      rw [Nat.add_comm n 1, Nat.add_assoc]
    rw [eq]
    exact once.comp ih

theorem regular_residual {L : Code} (hl : Reg L) (u : Word) : Reg (residual L u) := by
  apply hl.subset
  rintro _ ⟨v, rfl⟩
  refine ⟨u ++ v, ?_⟩
  ext w
  change (u ++ v) ++ w ∈ L ↔ u ++ (v ++ w) ∈ L
  rw [List.append_assoc]

/-- An oriented shift, placed on one prefix, can move a point out of
any prescribed proper cylinder. -/
theorem escape (r : Word) (hr : r ≠ []) (c : Bool) :
    ∃ q : Insert.Pair, Insert.Valid q ∧ ∃ x, ∀ y, q c (front r x) ≠ front r y := by
  induction r using List.reverseRecOn with
  | nil => exact (hr rfl).elim
  | append_singleton p b _ =>
    let f := Insert.flip (c != b) Insert.binaryShift
    let d : Unit → Word := fun _ => p
    have hd : Insert.Sep d := fun _ _ _ _ _ => Subsingleton.elim _ _
    let x : Bits := fun _ => !b
    have hbit : f c (front [b] x) 0 = !b := by cases b <;> cases c <;> rfl
    refine ⟨Insert.pack d (fun _ => f),
      Insert.pack_valid hd (fun _ => Insert.binaryShift_valid.flip _), x, ?_⟩
    intro y he
    rw [front_append, front_append, front_eq p, front_eq p] at he
    have run := Insert.pack_in hd (fun _ => f) c () (front [b] x)
    have eq : f c (front [b] x) = front [b] y := Insert.put_inj p (run.symm.trans he)
    have bad : (!b) = b := hbit.symm.trans (congrFun eq 0)
    exact Bool.not_ne_self b bad

/-- p false and p true denote the source and target prefixes respectively. -/
def Preserves (F : Insert.Pair → Insert.Pair) (p : Bool → Word) : Prop :=
  ∀ q, Insert.Valid q → ∀ b x, ∃ y, F q b (front (p b) x) = front (p (!b)) y

variable {F : Insert.Pair → Insert.Pair} {p : Bool → Word}

/-- Cancelling the reference map gives a self-map of each tile for each valid oracle. -/
theorem Preserves.relative (hp : Preserves F p) (q : Insert.Pair)
    (hq : Insert.Valid q) (b : Bool) (x : Bits) :
    ∃ y, F Insert.blank (!b) (F q b (front (p b) x)) = front (p b) y := by
  obtain ⟨z, hz⟩ := hp q hq b x
  obtain ⟨y, hy⟩ := hp _ Insert.blank_valid (!b) z
  exact ⟨y, by rw [hz, hy, Bool.not_not]⟩

theorem no_crossing (hf : Admissible F) (hp : Preserves F p)
    {b c : Bool} {u v r : Word} (h : Transfer.Call (view F b) c u v)
    (hr : p b = u ++ r) : r = [] := by
  by_contra hn
  obtain ⟨q, hq, x, hx⟩ := escape r hn c
  obtain ⟨y, hy⟩ := hp.relative q hq b x
  have eq : F q b (front u (front r x)) = F Insert.blank b (front u (q c (front r x))) :=
    (h q _).trans (h Insert.blank _).symm
  rw [hr, front_append, front_append, eq, (hf.family.valid _ Insert.blank_valid).undo] at hy
  exact hx y (front_inj u hy)

/-- A hit inside the tile occurs at an input label extending the tile prefix. -/
theorem hit_inside (hf : Admissible F) (hp : Preserves F p)
    {b : Bool} {x : Bits} (h : Transfer.Hit (view F b) (front (p b) x)) :
    ∃ c u v y, Transfer.Call (view F b) c (p b ++ u) v ∧ x = front u y := by
  obtain ⟨c, w, v, y, hw, he⟩ := h
  rcases comparable (p b) w x y he with ⟨r, hr⟩ | ⟨r, rfl⟩
  · rw [no_crossing hf hp hw hr, List.append_nil] at hr
    subst w
    exact ⟨c, [], v, x, by simpa using hw, rfl⟩
  · rw [front_append] at he
    exact ⟨c, r, v, y, hw, front_inj _ he⟩

/-- The template alone determines the output prefix of any request in the tile. -/
theorem output_inside (hp : Preserves F p) {b c : Bool} {u v : Word}
    (h : Transfer.Call (view F b) c (p b ++ u) v) : ∃ d, v = p (!b) ++ d := by
  have hv : ∀ x, ∃ z, front v x = front (p (!b)) z := by
    intro x
    obtain ⟨z, hz⟩ := hp _ Insert.blank_valid b (front u x)
    rw [← front_append] at hz
    exact ⟨z, (h Insert.blank x).symm.trans hz⟩
  choose t ht using hv
  obtain ⟨d, hd, _⟩ := factors _ _ t ht
  exact ⟨d, hd⟩

/-- The confinement derived using valid parameters actually holds for
all oracle pairs. -/
theorem all_oracles (hf : Admissible F) (hp : Preserves F p)
    (q : Insert.Pair) (b : Bool) (x : Bits) :
    ∃ y, F q b (front (p b) x) = front (p (!b)) y := by
  by_cases hit : Transfer.Hit (view F b) (front (p b) x)
  · obtain ⟨c, u, v, y, hu, rfl⟩ := hit_inside hf hp hit
    obtain ⟨d, rfl⟩ := output_inside hp hu
    refine ⟨front d (q c y), ?_⟩
    rw [← front_append, ← front_append]
    exact hu q y
  · obtain ⟨y, hy⟩ := hp _ Insert.blank_valid b x
    exact ⟨y, ((hf.rational b).locality _ hit q).trans hy⟩

/-- The actual paired restriction, with one fixed number of bits stripped
from the output in each direction. -/
def restrict (F : Insert.Pair → Insert.Pair) (p : Bool → Word)
    (q : Insert.Pair) (b : Bool) (x : Bits) : Bits :=
  strip (p (!b)).length (F q b (front (p b) x))

theorem equation (hf : Admissible F) (hp : Preserves F p)
    (q : Insert.Pair) (b : Bool) (x : Bits) :
    F q b (front (p b) x) = front (p (!b)) (restrict F p q b x) := by
  obtain ⟨y, hy⟩ := all_oracles hf hp q b x
  rw [restrict, hy, strip_front]

theorem at_state (hf : Admissible F) (hp : Preserves F p) (b : Bool) :
    Transfer.AtState (view F b) (p b) (p (!b)) (view (restrict F p) b) :=
  fun q x => equation hf hp q b x

theorem valid (hf : Admissible F) (hp : Preserves F p)
    (q : Insert.Pair) (hq : Insert.Valid q) : Insert.Valid (restrict F p q) := by
  have h := hf.family.valid _ hq
  have eq := equation hf hp q
  constructor
  · intro b x
    have undo := h.undo b (front (p b) x)
    rw [eq b x, eq (!b) _, Bool.not_not] at undo
    exact front_inj _ undo
  · intro b x n
    obtain ⟨m, hm⟩ := h.cont b (front (p b) x) (n + (p (!b)).length)
    refine ⟨m, ?_⟩
    intro y hy i hi
    have ha : Insert.Agree m (front (p b) x) (front (p b) y) := by
      rw [front_eq, front_eq]
      exact (hy.put_left _).weaken (Nat.le_add_right _ _)
    exact hm _ ha (i + (p (!b)).length) (Nat.add_lt_add_right hi _)
  · intro b x y hxy
    have ha : Insert.Earlier (front (p b) x) (front (p b) y) := by
      rw [front_eq, front_eq, Insert.earlier_put]
      exact hxy
    have hb := h.inc b _ _ ha
    rwa [eq b x, eq b y, front_eq, front_eq, Insert.earlier_put] at hb

theorem dense (hf : Admissible F) (hp : Preserves F p) :
    Insert.Patches (restrict F p Insert.blank) := by
  intro b
  apply (Postcompose.dense_iff _ _).mp
  have hr : Reads (F Insert.blank b) (p b) (p (!b)) (restrict F p Insert.blank b) :=
    equation hf hp _ b
  exact hr.dense ((Postcompose.dense_iff _ b).mpr (hf.family.patches b))

/-- Removing the tile prefix changes each signed request language into
its left quotient. -/
theorem calls_eq (hf : Admissible F) (hp : Preserves F p) (b c : Bool) :
    Transfer.calls (view (restrict F p) b) c = residual (Transfer.calls (view F b) c) (p b) :=
  ((at_state hf hp b).residual_calls c).symm

theorem rational (hf : Admissible F) (hp : Preserves F p) (b : Bool) :
    Transfer.Rational (view (restrict F p) b) := by
  let G := view (restrict F p) b
  have h := hf.rational b
  refine ⟨(finite_strip (p (!b)).length).comp (h.1.comp (finite_front (p b))),
    Transfer.calls G, ?_, fun _ _ h => h, ?_⟩
  · intro c
    change Reg (Transfer.calls (view (restrict F p) b) c)
    rw [calls_eq hf hp]
    exact regular_residual (h.bounded.regular c) _
  · intro x hx q
    have hn : ¬ Transfer.Hit (view F b) (front (p b) x) := by
      intro hit
      obtain ⟨c, u, v, y, hu, he⟩ := hit_inside hf hp hit
      apply hx
      refine ⟨c, u, y, ?_, he⟩
      change u ∈ Transfer.calls (view (restrict F p) b) c
      rw [calls_eq hf hp]
      exact ⟨v, hu⟩
    exact congrArg (strip (p (!b)).length) (h.locality _ hn q)

theorem admissible (hf : Admissible F) (hp : Preserves F p) :
    Admissible (restrict F p) :=
  ⟨⟨valid hf hp, Postcompose.family_calls (rational hf hp), dense hf hp⟩, rational hf hp⟩

def ends (u v : Word) : Bool → Word
  | false => u
  | true => v

theorem preserves_of_image (hf : Admissible F) (u v : Word)
    (hm : ∀ q, Insert.Valid q →
      (F q false) '' (Set.range (front u)) = Set.range (front v)) :
    Preserves F (ends u v) := by
  intro q hq b x
  have he := hm q hq
  cases b with
  | false =>
    have hx : F q false (front u x) ∈ Set.range (front v) := by
      rw [← he]
      exact ⟨front u x, ⟨x, rfl⟩, rfl⟩
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, hy.symm⟩
  | true =>
    have hx : front v x ∈ (F q false) '' (Set.range (front u)) := by
      rw [he]
      exact ⟨x, rfl⟩
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hx
    refine ⟨y, ?_⟩
    change F q true (front v x) = front u y
    rw [← hy]
    exact (hf.family.valid q hq).undo false _

/-- An admissible family carrying one cylinder onto another for every valid
parameter admits a paired restriction. Its equations hold on every pair. -/
theorem tile (hf : Admissible F) (u v : Word)
    (hm : ∀ q, Insert.Valid q →
      (F q false) '' (Set.range (front u)) = Set.range (front v)) :
    ∃ G : Insert.Pair → Insert.Pair, Admissible G ∧
      (∀ q x, F q false (front u x) = front v (G q false x)) ∧
      (∀ q x, F q true (front v x) = front u (G q true x)) := by
  have hp := preserves_of_image hf u v hm
  exact ⟨restrict F (ends u v), admissible hf hp,
    fun q x => equation hf hp q false x, fun q x => equation hf hp q true x⟩

#print axioms K2179.Restrict.no_crossing
#print axioms K2179.Restrict.calls_eq
#print axioms K2179.Restrict.admissible
#print axioms K2179.Restrict.tile

end K2179.Restrict
