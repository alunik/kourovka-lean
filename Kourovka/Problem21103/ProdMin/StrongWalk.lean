import ProdMin.StrongBase

/-!
# Descending walks stable at points of high cofinality

For a target `a < b`, take the least enumeration index of a point between
`a` and `b`, including `a` and excluding `b`. At a target of cofinality at
least `#K`, all points with earlier indices lie below a common strict bound.
Lowering the target slightly therefore preserves the first step. Well-founded
induction then gives stability of the entire walk down to the old target.
-/

noncomputable section
namespace ProdMin.Strong

open Cardinal Order Set

variable {A K : Type} [LinearOrder A] [WellFoundedLT A] [IsRegularCardinalOrder A]
  [LinearOrder K] [WellFoundedLT K]

private def step (h : #A = succ #K) {a b : A} (hab : a < b) : Iio b :=
  Function.argminOn (enumBelow h b) {x : Iio b | a ≤ x.val} ⟨⟨a,hab⟩, le_rfl⟩

private lemma le_step (h : #A = succ #K) {a b : A} (hab : a < b) :
    a ≤ (step h hab).val :=
  Function.argminOn_mem (enumBelow h b) {x : Iio b | a ≤ x.val} ⟨⟨a,hab⟩, le_rfl⟩

private lemma step_min (h : #A = succ #K) {a b : A} (hab : a < b)
    (u : Iio b) (hu : a ≤ u.val) :
    enumBelow h b (step h hab) ≤ enumBelow h b u :=
  Function.argminOn_le (enumBelow h b) {x : Iio b | a ≤ x.val} (a := u) hu

private def walk (h : #A = succ #K) (a : A) : A → List A :=
  wellFounded_lt.fix fun b rec =>
    if hab : a < b then b :: rec (step h hab).val (step h hab).property else []

private lemma walk_lt (h : #A = succ #K) {a b : A} (hab : a < b) :
    walk h a b = b :: walk h a (step h hab).val := by
  rw [walk, wellFounded_lt.fix_eq, dite_eq_left hab]

private lemma walk_self (h : #A = succ #K) (a : A) : walk h a a = [] := by
  rw [walk, wellFounded_lt.fix_eq, dite_eq_right (lt_irrefl a)]

variable [Nonempty A] [NoMaxOrder A] [IsRegularCardinalOrder K]

private lemma step_stable (h : #A = succ #K) {d b : A} (hd : High K d)
    (hdb : d < b) :
    ∃ x < d, ∀ a, x < a → ∀ had : a < d, step h (had.trans hdb) = step h hdb := by
  let e := enumBelow h b
  let u := step h hdb
  let P := {v : Iio b | e v < e u}
  let j : P ↪ Iio (e u) :=
    ⟨fun v => ⟨e v.val, v.property⟩,
      fun _ _ he => Subtype.ext (e.injective (congrArg Subtype.val he))⟩
  have hp : #P < #K :=
    ((le_def _ _).mpr ⟨j⟩).trans_lt (mk_Iio_lt (e u) (ord_cardinalMk (α := K)))
  have hb (v : P) : v.val.val < d :=
    lt_of_not_ge fun hv => (show e v.val < e u from v.property).not_ge (step_min h hdb v.val hv)
  obtain ⟨x, hxd, hx⟩ := hd.fn hp (fun v : P => v.val.val) hb
  refine ⟨x, hxd, ?_⟩
  intro a hxa had
  apply e.injective
  refine le_antisymm (step_min h _ u (had.le.trans (le_step h hdb))) ?_
  by_contra! hn
  exact (hx ⟨step h (had.trans hdb), hn⟩).not_ge
    (hxa.le.trans (le_step h (had.trans hdb)))

private lemma walk_stable (h : #A = succ #K) {d : A} (hd : High K d)
    (b : A) (hdb : d < b) :
    ∃ x < d, ∀ a, x < a → a < d → walk h a b = walk h d b ++ walk h a d := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    obtain ⟨x, hxd, hx⟩ := step_stable h hd hdb
    rcases (le_step h hdb).eq_or_lt with he | hl
    · refine ⟨x, hxd, ?_⟩
      intro a hxa had
      rw [walk_lt h (had.trans hdb), walk_lt h hdb, hx a hxa had,
        ← he, walk_self, List.cons_append, List.nil_append]
    · obtain ⟨y, hyd, hy⟩ := ih _ (step h hdb).property hl
      refine ⟨max x y, max_lt hxd hyd, ?_⟩
      intro a hza had
      obtain ⟨hxa, hya⟩ := max_lt_iff.mp hza
      rw [walk_lt h (had.trans hdb), walk_lt h hdb, hx a hxa had,
        hy a hya had, List.cons_append]

/-- Descending walks through a successor cardinal split at each high point
between the starting point and all sufficiently close lower targets. -/
theorem walks [Nonempty K] [NoMaxOrder K] [Infinite K] (h : #A = succ #K) :
    ∃ W : A → A → List A, (∀ a b, a < b → ∃ L, W a b = b :: L) ∧
    (∀ d b, High K d → d < b → ∃ x < d, ∀ a, x < a → a < d →
      W a b = W d b ++ W a d) :=
  ⟨walk h, fun _ _ hab => ⟨_, walk_lt h hab⟩, fun _ b hd => walk_stable h hd b⟩

end ProdMin.Strong
