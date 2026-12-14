import K814.Merge
import K814.Noetherian

/-!
# Forcing a prescribed series by finitely many comparisons

Rank one determines the levels of all elements from the strict order of
a finite set meeting every level. A sequence of pair extensions forces
this order. Each previous constraint persists by pullback.
-/

namespace K814

variable {G : Type} [Group G] {r t : G → G → Prop}

/-- If a product of two nonzero powers drops strictly below the first
factor's level, the original elements have the same level. -/
private theorem same_of_drop (s : ISeries t) {x y : G} {m n : ℤ}
    (hm : m ≠ 0) (hn : n ≠ 0) (drop : ¬ t x (x ^ m * y ^ n)) : t x y ∧ t y x := by
  obtain ⟨hxm, hmx⟩ := s.zpowLevel x m hm
  obtain ⟨hyn, hny⟩ := s.zpowLevel y n hn
  let z := x ^ m * y ^ n
  have hzx : t z x := (s.total x z).resolve_left drop
  have hyx : t y x := by
    apply s.trans hny
    simpa [z] using s.mul (s.trans (s.inv _) hxm) hzx
  have hzy : t z y := by
    refine (s.total z y).resolve_right ?_
    intro hyz
    apply drop
    apply s.trans hmx
    simpa [z] using s.mul (s.refl z) (s.trans (s.inv _) (s.trans hyn hyz))
  refine ⟨s.trans hmx ?_, hyx⟩
  simpa [z] using s.mul hzy (s.trans (s.inv _) hyn)

/-- The set need only meet all levels. It can contain several elements
of a given level. -/
private theorem determined (sr : ISeries r) (st : ISeries t) (S : Set G)
    (hS : S.Finite) (cover : ∀ x, ∃ y ∈ S, r x y ∧ r y x)
    (strict : ∀ x ∈ S, ∀ y ∈ S, r x y → ¬ r y x → ¬ t y x) :
    ∀ x y, t x y ↔ r x y := by
  let down (x : G) := {a ∈ S | r a x}
  have wf : WellFounded (fun a x : G => (down a).ncard < (down x).ncard) :=
    (measure fun x : G => (down x).ncard).wf
  have rep (x : G) : x ∈ S → ∀ y, r x y → r y x → t x y ∧ t y x := by
    induction x using wf.induction with
    | h x ih =>
      intro hx y hxy hyx
      by_cases h1 : x = 1
      · subst x
        rw [sr.sep y hyx]
        exact ⟨st.refl _, st.refl _⟩
      obtain ⟨m, n, hm, hn, drop⟩ := sr.rankOne x y h1 hxy hyx
      let z := x ^ m * y ^ n
      obtain ⟨a, ha, hza, haz⟩ := cover z
      have hax := sr.trans haz ((sr.total x z).resolve_left drop)
      have hxa : ¬ r x a := fun h => drop (sr.trans h haz)
      have hsub : down a ⊂ down x := by
        refine ⟨fun _ h => ⟨h.1, sr.trans h.2 hax⟩, ?_⟩
        intro h
        exact hxa (h (show x ∈ down x from ⟨hx, sr.refl _⟩)).2
      have hlt := Set.ncard_lt_ncard hsub (hS.sep _)
      have hta := (ih a hlt ha z haz hza).2
      exact same_of_drop st hm hn (fun h => strict a ha x hx hax hxa (st.trans h hta))
  have separate (x y : G) (h : ¬ r x y) : ¬ t x y := by
    obtain ⟨a, ha, hxa, hax⟩ := cover x
    obtain ⟨b, hb, hyb, hby⟩ := cover y
    have hba := sr.trans hby (sr.trans ((sr.total x y).resolve_left h) hxa)
    have hab : ¬ r a b := fun hab => h (sr.trans hxa (sr.trans hab hby))
    intro hxy
    exact strict b hb a ha hba hab
      (st.trans (rep a ha x hax hxa).1 (st.trans hxy (rep b hb y hby hyb).2))
  intro x y
  constructor
  · intro h
    by_contra hxy
    exact separate x y hxy h
  · intro hxy
    by_cases hyx : r y x
    · obtain ⟨a, ha, hxa, hax⟩ := cover x
      exact st.trans (rep a ha x hax hxa).2
        (rep a ha y (sr.trans hax hxy) (sr.trans hyx hxa)).1
    exact (st.total x y).resolve_right (separate y x hyx)

private theorem forceFinite (force : ForcePair) [Group.FG G] (ln : LN G)
    (sr : ISeries r) (P : Set (G × G)) (hP : P.Finite)
    (ordered : ∀ p ∈ P, r p.1 p.2 ∧ ¬ r p.2 p.1) :
    ∃ (U : Type) (_ : Group U) (_ : Group.FG U) (s : U → U → Prop) (i : G →* U),
      LN U ∧ ISeries s ∧ Function.Injective i ∧ (∀ x y, s (i x) (i y) ↔ r x y) ∧
      ∀ t : U → U → Prop, ISeries t → ∀ p ∈ P, ¬ t (i p.2) (i p.1) := by
  induction P, hP using Set.Finite.induction_on with
  | empty =>
    refine ⟨G, inferInstance, inferInstance, r, MonoidHom.id G, ln, sr,
      Function.injective_id, fun _ _ => Iff.rfl, ?_⟩
    intro t st p hp
    exact (Set.notMem_empty p hp).elim
  | @insert p P _ _ ih =>
    obtain ⟨U, gU, fgU, s, i, lnU, ss, hi, pull, prev⟩ :=
      ih (fun q hq => ordered q (Set.mem_insert_of_mem _ hq))
    obtain ⟨hle, hlt⟩ := ordered p (Set.mem_insert _ _)
    obtain ⟨W, gW, fgW, u, j, lnW, su, hj, res, fresh⟩ :=
      force lnU s ss (i p.1) (i p.2) ((pull _ _).mpr hle) (fun h => hlt ((pull _ _).mp h))
    refine ⟨W, gW, fgW, u, j.comp i, lnW, su, hj.comp hi,
      fun x y => (res _ _).trans (pull x y), ?_⟩
    intro t st q hq
    rcases Set.mem_insert_iff.mp hq with rfl | hq
    · exact fresh t st
    · exact prev _ (st.pull j hj) q hq

/-- Finitely many pair extensions suffice to force the prescribed series
on the whole embedded subgroup. -/
theorem controllers (force : ForcePair) : Controllers := by
  intro A _ _ ln r sr
  obtain ⟨S, hS, cover⟩ := finite_levels ln r sr
  let P := {p : A × A | p ∈ S ×ˢ S ∧ r p.1 p.2 ∧ ¬ r p.2 p.1}
  have hP : P.Finite := (hS.prod hS).subset (fun _ h => h.1)
  obtain ⟨U, gU, fgU, s, i, lnU, ss, hi, _, forced⟩ :=
    forceFinite force ln sr P hP (fun _ h => h.2)
  refine ⟨U, gU, fgU, i, lnU, hi, ⟨s, ss⟩, ?_⟩
  intro t st
  exact determined sr (st.pull i hi) S hS cover
    (fun x hx y hy hxy hyx => forced t st (x, y) ⟨⟨hx, hy⟩, hxy, hyx⟩)

end K814
