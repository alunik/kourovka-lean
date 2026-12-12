import K2179.Limit

/-! Two levels of stack extraction.
A fixed script reads variable chart data at V. The three charts read there
can have unbounded complexity. They give the input and output shifts and
the final transport at U. All exponents use the same script.
The spatial realization of the data below is a separate obligation. -/

namespace K2179
variable {H : Type} [Group H] {d : ℕ}

theorem eval_append (s : Fin d → H) (u v : Word d) :
    eval s (u ++ v) = eval s u * eval s v := by
  rw [eval, eval, eval, ← FreeGroup.mul_mk, map_mul]

theorem eval_inv (s : Fin d → H) (u : Word d) :
    eval s (FreeGroup.invRev u) = (eval s u)⁻¹ := by
  rw [eval, eval, ← FreeGroup.inv_mk, map_inv]

/-- In the chart group K, P is the stack, S the shift, and B the map in
the first box. j embeds all output boxes of this type simultaneously.
The equation involving A is local conjugacy on the support of R. -/
def Stored (A R L T y : H) : Prop :=
  ∃ (K : Type) (_ : Group K) (j : K →* H) (P S B : K),
    P * S = B * S * P ∧
    A * R * A⁻¹ = j (P * S * P⁻¹) ∧
    L = j S ∧ T * j B * T⁻¹ = y

def readSlot (A R L T : H) : H := T * (A * R * A⁻¹ * L⁻¹) * T⁻¹

theorem Stored.read {A R L T y : H} (h : Stored A R L T y) :
    readSlot A R L T = y := by
  obtain ⟨K, inst, j, P, S, B, hp, hr, hl, hy⟩ := h
  rw [readSlot, hr, hl, hp, mul_inv_cancel_right, map_mul, mul_inv_cancel_right, hy]

structure Slot (α : Type) where
  inputShift : α
  outputShift : α
  move : α

def Slot.map {α β : Type} (f : α → β) (x : Slot α) : Slot β :=
  ⟨f x.inputShift, f x.outputShift, f x.move⟩

def compile (a : Fin d) (x : Slot (Word d)) : Word d :=
  x.move ++ ([(a,true)] ++ x.inputShift ++ [(a,false)] ++
    FreeGroup.invRev x.outputShift) ++ FreeGroup.invRev x.move

theorem eval_compile (s : Fin d → H) (a : Fin d) (x : Slot (Word d)) :
    eval s (compile a x) =
      readSlot (s a) (eval s x.inputShift) (eval s x.outputShift) (eval s x.move) := by
  have pos : eval s [(a,true)] = s a := by simp [eval]
  have neg : eval s [(a,false)] = (s a)⁻¹ := by simp [eval]
  simp only [compile, readSlot, eval_append, eval_inv, pos, neg]

abbrev Script (d : ℕ) := Slot (Slot (Word d))

def doubleRead (a : Fin d) (p : Script d) : Word d := compile a (p.map (compile a))

def AtController (s : Fin d → H) (a : Fin d) (x : Slot (Word d)) (R : H) : Prop :=
  Stored (s a) (eval s x.inputShift) (eval s x.outputShift) (eval s x.move) R

def AtBoth (s : Fin d → H) (a : Fin d) (p : Script d) (y : H) : Prop :=
  ∃ R L T : H, AtController s a p.inputShift R ∧
    AtController s a p.outputShift L ∧ AtController s a p.move T ∧
    Stored (s a) R L T y

theorem AtBoth.read {s : Fin d → H} {a : Fin d} {p : Script d} {y : H}
    (h : AtBoth s a p y) : eval s (doubleRead a p) = y := by
  obtain ⟨R, L, T, hR, hL, hT, hy⟩ := h
  unfold AtController at hR hL hT
  simp only [doubleRead, Slot.map, eval_compile, hR.read, hL.read, hT.read, hy.read]

/-- The factors may depend on the tuple, and their product is ordered. -/
def factorWord (a : Fin d) (ps : List (Script d)) : Word d :=
  ps.flatMap (doubleRead a)

theorem read_factors {s : Fin d → H} {a : Fin d} {ps : List (Script d)} {ys : List H}
    (h : List.Forall₂ (AtBoth s a) ps ys) : eval s (factorWord a ps) = ys.prod := by
  induction h with
  | nil => simp [factorWord, eval]
  | cons he _ ih =>
    unfold factorWord at *
    rw [List.flatMap_cons, eval_append, he.read, ih, List.prod_cons]

/-- An invariant on parameter families with local factorizations, before
turning those factorizations into permanent word identities. -/
structure Atlas (H : Type) [Group H] (d : ℕ) where
  a : Fin d
  stages : Set (Set (Fin d → H))
  start : stages.Nonempty
  inhabited : ∀ U ∈ stages, U.Nonempty
  marked : ∃ i : Fin d, ∀ U ∈ stages, ∀ s ∈ U, s i ≠ 1
  localize : ∀ U ∈ stages, ∀ g : Word d, ∃ ps : List (Script d), ∀ N : ℕ, 0 < N →
    ∃ V ∈ stages, V ⊆ U ∧ ∀ s ∈ V,
      ∃ ys : List H, List.Forall₂ (AtBoth s a) ps ys ∧ eval s g ^ N = ys.prod

def Atlas.scheme (A : Atlas H d) : Scheme H d where
  stages := A.stages
  start := A.start
  inhabited := A.inhabited
  marked := A.marked
  refine := by
    intro U hU g
    obtain ⟨ps, hps⟩ := A.localize U hU g
    refine ⟨(factorWord A.a ps).length, fun N => ?_⟩
    cases N with
    | zero =>
      refine ⟨U, hU, Set.Subset.rfl, [], Nat.zero_le _, ?_⟩
      intro s _
      simp [eval]
    | succ n =>
      obtain ⟨V, hV, hVU, hloc⟩ := hps _ (Nat.succ_pos n)
      refine ⟨V, hV, hVU, factorWord A.a ps, le_rfl, ?_⟩
      intro s hs
      obtain ⟨ys, hy, heq⟩ := hloc s hs
      exact heq.trans (read_factors hy).symm

theorem answer_of_atlas (A : Atlas Line d) : Question :=
  answer_of_line ⟨d, ⟨A.scheme⟩⟩

#print axioms answer_of_atlas
end K2179
