import K2179.Recoding
import K2179.Controller

/-! Two independent locations for storage and coordinate changes. Each
target is a restricted word at baseline. Controller choices are made *after*
seeing the deep addresses. They do not affect any variable part of a target. -/
namespace K2179.Letters
open K2179.Sep K2179.Bridge
noncomputable section

variable {τ C : Type} [Finite τ]

/-- The input supplied by a clipped word on a finite stretch. Coordinates
c vary the controller region. Coordinates q vary the storage region. -/
structure Targets (τ C : Type) where
  base : C
  H : τ → C → Insert.Pair → Insert.Pair
  W : τ → List Letter
  u : τ → Word
  v : τ → Word
  valid : ∀ t c q, Insert.Valid q → Insert.Valid (H t c q)
  baseline : ∀ t q (hq : Insert.Valid q) x,
    run (W t) hq (front (u t) x) = front (v t) (H t base q false x)
  rational : ∀ t c q, Insert.Valid q → FiniteState (q false) → DensePatches (q false) →
    FiniteState (H t c q false) ∧ DensePatches (H t c q false)
  disjoint : ∀ t c x, (∀ q, Insert.Valid q → H t c q false x = H t base q false x) ∨
    (∀ q r, Insert.Valid q → Insert.Valid r →
      H t base q false x = H t base r false x ∧ H t c q false x = H t c r false x)

variable (B : Targets τ C)

omit [Finite τ] in
theorem Targets.preserves (t : τ) (q : Insert.Pair) (hq : Insert.Valid q) :
    run (B.W t) hq '' Set.range (front (B.u t)) = Set.range (front (B.v t)) := by
  ext y
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,(B.baseline t q hq x).symm⟩
  · rintro ⟨x,rfl⟩
    refine ⟨_,⟨B.H t B.base q true x,rfl⟩,?_⟩
    rw [B.baseline t q hq]
    exact congrArg (front (B.v t)) ((B.valid t _ _ hq).undo true x)

/-- One common pair of prefixes works for all subsequent choices of c. -/
theorem Targets.prepare :
    ∃ (E : Letter) (i j : Word),
      (∀ f x, E.F f false (front i x) = front j (f false x)) ∧
      ∀ c, ∃ R : τ → Letter, ∀ t q, Insert.Valid q → (R t).F q = B.H t c (E.F q) := by
  obtain ⟨E,i,j,F,he,hf⟩ := normalize_tiles B.W B.u B.v [] B.preserves
  refine ⟨E,i,j,he,?_⟩
  intro c
  have agree (t : τ) (q : Insert.Pair) (hq : Insert.Valid q) (x : Bits) :
      (F t).F q false x = B.H t B.base (E.F q) false x :=
    front_inj _ ((hf t q hq x).symm.trans (B.baseline t _ (E.ok.family.valid _ hq) x))
  let H := fun t q => B.H t c (E.F q)
  have ch (t : τ) : Controller.Change (F t).F (H t) := by
    intro x
    rcases B.disjoint t c x with h | h
    · exact Or.inl fun q hq => (h _ (E.ok.family.valid _ hq)).trans (agree t q hq x).symm
    · have e := fun q (hq : Insert.Valid q) => h _ _ (E.ok.family.valid _ hq)
        (E.ok.family.valid _ Insert.blank_valid)
      exact Or.inr ⟨fun q hq => (agree t q hq x).trans
        ((e q hq).1.trans (agree t _ Insert.blank_valid x).symm), fun q hq => (e q hq).2⟩
  have rat (t : τ) := B.rational t c _ (E.ok.family.valid _ Insert.blank_valid)
    E.base.finite E.base.dense
  choose G hG eq using fun t => Controller.replace (H := H t) (F t).ok
    (fun q hq => B.valid t c _ (E.ok.family.valid q hq)) (rat t).1 (rat t).2 (ch t)
  exact ⟨fun t => ⟨G t,hG t⟩,eq⟩

/-- The selected controller supplies whatever coordinate changes are needed
at the finite pair of addresses. Every slot stores the actual transformation
at the chosen controller and storage value, for *all* remaining parameters. -/
theorem Targets.program {d : Option τ → Word}
    (hd : Insert.Sep d) (hl : ∀ t, 0 < (d t).length)
    (supply : Word → Word → C) :
    ∃ (Q : Letter) (i j : Word),
      (∀ q x, Q.F q false (front (i ++ d none) x) = front (j ++ d none) (q false x)) ∧
      (∀ t q, Insert.Valid q → ∀ x, Q.F q false (front (i ++ d (some t)) x) =
        front (j ++ d (some t)) (Insert.stack (B.H t (supply i j) (Q.F q)) false x)) := by
  obtain ⟨E,i,j,he,hR⟩ := B.prepare
  obtain ⟨R,hr⟩ := hR (supply i j)
  obtain ⟨P,Q,hQ,free,stack⟩ := write_slots hd hl E i j he R
  refine ⟨Q,i,j,free,?_⟩
  intro t q hq x
  rw [stack, hr t _ (P.ok.family.valid q hq), hQ q]

#print axioms Targets.prepare
#print axioms Targets.program
end
end K2179.Letters
