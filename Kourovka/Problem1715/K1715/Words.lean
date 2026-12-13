import K1715.Sift

namespace K1715.Tests

variable {G : Type} [Group G] [DecidableEq G] (T : Tests G)

/-! The product of a nonempty legal word fails the test at its first level.
This also gives uniqueness for any dictionary with distinct labels. -/

section Dictionary

variable {S : Set G}

private theorem prod_before (j : ℕ) (w : List G) (h : ∀ a ∈ w, j < T.level a) :
    w.prod ∈ T.H j :=
  (T.H j).list_prod_mem (fun a ha => T.level_before a j (h a ha))

private theorem suffix_passes {a : G} {w : List G} (hw : T.Legal S (a :: w)) :
    w.prod ∈ T.H (T.level a) :=
  T.prod_before _ _ (List.pairwise_cons.mp hw.2).1

private theorem first_fails (hs : T.Good S) {a : G} {w : List G}
    (hw : T.Legal S (a :: w)) : (a :: w).prod ∉ T.H (T.level a) := by
  rw [List.prod_cons, (T.H _).mul_mem_cancel_right (T.suffix_passes hw)]
  exact T.level_fail a (hs.1 a (hw.1 a List.mem_cons_self))

private theorem passes_iff (hs : T.Good S) (b : ℕ) {w : List G} (hw : T.Legal S w) :
    (∀ j < b, w.prod ∈ T.H j) ↔ ∀ a ∈ w, b ≤ T.level a := by
  constructor
  · intro h
    cases w with
    | nil => simp
    | cons a w =>
      have ha : b ≤ T.level a := le_of_not_gt (fun hlt => T.first_fails hs hw (h _ hlt))
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact ha.trans ((List.pairwise_cons.mp hw.2).1 x hx).le
  · exact fun h j hj => T.prod_before j w (fun a ha => hj.trans_le (h a ha))

private theorem first_le (hs : T.Good S) {a b : G} {v w : List G}
    (hv : T.Legal S (a :: v)) (hw : T.Legal S (b :: w))
    (h : (a :: v).prod = (b :: w).prod) : T.level a ≤ T.level b := by
  apply le_of_not_gt
  intro hlt
  apply T.first_fails hs hw
  rw [← h]
  apply T.prod_before
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hlt
  · exact hlt.trans ((List.pairwise_cons.mp hv.2).1 x hx)

private theorem suffix_legal {a : G} {w : List G} (hw : T.Legal S (a :: w)) :
    T.Legal S w :=
  ⟨fun x hx => hw.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp hw.2).2⟩

private theorem prod_injective (hs : T.Good S) {v w : List G}
    (hv : T.Legal S v) (hw : T.Legal S w) (h : v.prod = w.prod) : v = w := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons b w =>
      exact False.elim (T.first_fails hs hw (by rw [← h]; exact (T.H _).one_mem))
  | cons a v ih =>
    cases w with
    | nil =>
      exact False.elim (T.first_fails hs hv (by rw [h]; exact (T.H _).one_mem))
    | cons b w =>
      have hl := le_antisymm (T.first_le hs hv hw h) (T.first_le hs hw hv h.symm)
      have ha := hv.1 a List.mem_cons_self
      have hb := hw.1 b List.mem_cons_self
      rw [List.prod_cons, List.prod_cons] at h
      have hab : a = b := by
        apply hs.2 a ha b hb
        refine ⟨hs.1 a ha, hs.1 b hb, hl, ?_⟩
        have hw' : w.prod ∈ T.H (T.level a) := hl.symm ▸ T.suffix_passes hw
        rw [← (T.H _).mul_mem_cancel_right hw', mul_assoc, ← h, inv_mul_cancel_left]
        exact T.suffix_passes hv
      subst b
      exact congrArg (List.cons a)
        (ih (T.suffix_legal hv) (T.suffix_legal hw) (mul_left_cancel h))

end Dictionary

variable (e : ℕ → G)

/-- The dictionary after the first s stages, before processing e s. -/
def table (s : ℕ) : List G :=
  (List.range s).foldl (fun B i => (T.step B (e i)).1) []

theorem table_succ (s : ℕ) :
    T.table e (s + 1) = (T.step (T.table e s) (e s)).1 := by
  simp [table, List.range_succ]

/-- The set of all letters that have entered some finite table. -/
def D : Set G := {a | ∃ s, a ∈ T.table e s}

/-- The stage word is computed using no information about later stages. -/
def word (s : ℕ) : List G := (T.step (T.table e s) (e s)).2

theorem good_table (s : ℕ) : T.Good {a | a ∈ T.table e s} := by
  induction s with
  | zero => simp [table, Good]
  | succ s ih =>
    rw [T.table_succ e s]
    exact (T.step_spec _ (e s) ih).2.1

theorem monotone_table : Monotone (fun s => {a | a ∈ T.table e s}) := by
  apply monotone_nat_of_le_succ
  intro s
  rw [T.table_succ e s]
  exact fun a ha => (T.step_spec _ (e s) (T.good_table e s)).1 a ha

theorem good : T.Good (T.D e) := by
  constructor
  · rintro a ⟨s, ha⟩
    exact (T.good_table e s).1 a ha
  · rintro a ⟨s, ha⟩ b ⟨t, hb⟩
    exact (T.good_table e (max s t)).2 a (T.monotone_table e (le_max_left s t) ha)
      b (T.monotone_table e (le_max_right s t) hb)

theorem legal (s : ℕ) : T.Legal (T.D e) (T.word e s) := by
  have h := (T.step_spec _ (e s) (T.good_table e s)).2.2.1
  refine ⟨fun a ha => ⟨s + 1, ?_⟩, h.2⟩
  rw [T.table_succ e s]
  exact h.1 a ha

theorem prod (s : ℕ) : (T.word e s).prod = e s :=
  (T.step_spec _ (e s) (T.good_table e s)).2.2.2

theorem unique {v w : List G} (hv : T.Legal (T.D e) v) (hw : T.Legal (T.D e) w)
    (h : v.prod = w.prod) : v = w :=
  T.prod_injective (T.good e) hv hw h

theorem exists_unique (he : Function.Surjective e) (g : G) :
    ∃! w : List G, T.Legal (T.D e) w ∧ w.prod = g := by
  obtain ⟨s, rfl⟩ := he g
  refine ⟨T.word e s, ⟨T.legal e s, T.prod e s⟩, ?_⟩
  exact fun _ h => T.unique e h.1 (T.legal e s) (h.2.trans (T.prod e s).symm)

theorem mem_iff (s : ℕ) : e s ∈ T.D e ↔ (T.word e s).length = 1 := by
  constructor
  · intro h
    have hsingle : T.Legal (T.D e) [e s] := by simp [Legal, h]
    have hw := T.unique e (T.legal e s) hsingle ((T.prod e s).trans List.prod_singleton.symm)
    rw [hw]
    rfl
  · intro h
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h
    have hmem : a ∈ T.D e := (T.legal e s).1 a (by simp [ha])
    rwa [← T.prod e s, ha, List.prod_singleton]

/-- Emit a generator at its first occurrence in the input enumeration. -/
def emit (s : ℕ) : Bool :=
  decide ((T.word e s).length = 1 ∧ ∀ i : Fin s, e i.val ≠ e s)

theorem emit_mem (s : ℕ) (h : T.emit e s = true) : e s ∈ T.D e := by
  rw [emit, decide_eq_true_eq] at h
  exact (T.mem_iff e s).mpr h.1

theorem emits_iff (he : Function.Surjective e) (g : G) :
    g ∈ T.D e ↔ ∃! s, T.emit e s = true ∧ e s = g := by
  constructor
  · intro hg
    let i := Nat.find (he g)
    have hi : e i = g := Nat.find_spec (he g)
    refine ⟨i, ⟨?_, hi⟩, ?_⟩
    · rw [emit, decide_eq_true_eq, ← T.mem_iff e i, hi]
      exact ⟨hg, fun j => Nat.find_min (he g) j.isLt⟩
    · rintro j ⟨hj, hjg⟩
      rw [emit, decide_eq_true_eq] at hj
      apply le_antisymm _ (Nat.find_min' (he g) hjg)
      exact le_of_not_gt (fun hij => hj.2 ⟨i, hij⟩ (hi.trans hjg.symm))
  · rintro ⟨s, ⟨hs, rfl⟩, _⟩
    exact T.emit_mem e s hs

theorem tail (b : ℕ) {w : List G} (hw : T.Legal (T.D e) w) :
    (∀ j < b, w.prod ∈ T.H j) ↔ ∀ a ∈ w, b ≤ T.level a :=
  T.passes_iff (T.good e) b hw

theorem finite_row_of_label (j : ℕ) {L : Type} [Finite L] (label : G → L)
    (h : ∀ a b, label a = label b → a⁻¹ * b ∈ T.H j) :
    {a ∈ T.D e | T.level a = j}.Finite := by
  refine Set.Finite.of_injOn (f := label) (fun _ _ => Set.mem_univ _) ?_ Set.finite_univ
  rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩ heq
  apply (T.good e).2 a ha b hb
  refine ⟨(T.good e).1 a ha, (T.good e).1 b hb, ha'.trans hb'.symm, ?_⟩
  rw [ha']
  exact h a b heq

theorem finite_row (j : ℕ) [Finite (G ⧸ T.H j)] :
    {a ∈ T.D e | T.level a = j}.Finite :=
  T.finite_row_of_label e j (fun a => (a : G ⧸ T.H j)) (fun _ _ h => QuotientGroup.eq.mp h)

end K1715.Tests
