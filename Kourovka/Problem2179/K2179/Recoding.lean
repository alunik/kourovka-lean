import K2179.Simultaneous
import K2179.Restrict

/-! The finite-stage recoding lemma. The stored transformations are
restrictions of words involving the very storage parameter being chosen.
There is no hypothesis on how deeply the common address lies. -/
namespace K2179.Letters
open K2179.Sep K2179.Bridge K2179.Wandering
noncomputable section

theorem specialize_ok (p : Word) {M : ℕ} (hm : 1 ≤ M) :
    Admissible (specialize p M) := by
  have h : Admissible (move M) := by
    have e : (fun f => power (move M f) 1) = move M := by
      funext f b x
      rfl
    rw [← e]
    exact finite_power hm
  have r (_ : Unit) : Reg {w | ∃ a : Unit, id a = () ∧ w = one p a} := by
    apply finite_regular
    apply (Set.finite_singleton p).subset
    rintro _ ⟨a,_,rfl⟩
    rfl
  exact Overlay.readout (apart p) id (fun | () => r ()) (fun _ => move M) (fun _ => h)

variable {τ : Type} [Finite τ] {d : Option τ → Word}

/-- The normalized targets first obtained with the other tile frozen.
The two addresses are chosen here, before the contents are supplied. -/
theorem normalize_tiles (W : τ → List Letter) (u v : τ → Word) (a : Word)
    (preserves : ∀ t q (hq : Insert.Valid q),
      (run (W t) hq) '' Set.range (front (u t)) = Set.range (front (v t))) :
    ∃ (E : Letter) (i j : Word) (R : τ → Letter),
      (∀ f x, E.F f false (front i x) = front j (f false x)) ∧
      ∀ t q (hq : Insert.Valid q) x,
        run (W t) (E.ok.family.valid q hq) (front (u t) x) = front (v t) ((R t).F q false x) := by
  obtain ⟨p,M,T,hm,hT⟩ := simultaneous W a
  let E : Letter := ⟨specialize (a ++ p) M, specialize_ok _ hm⟩
  have ht (t : τ) (q : Insert.Pair) (hq : Insert.Valid q) :
      ((T t).F q false) '' Set.range (front (u t)) = Set.range (front (v t)) := by
    change ((T t).atPair hq) '' _ = _
    rw [← hT t hq]
    exact preserves t _ _
  choose F hF hFR _ using fun t => Restrict.tile (T t).ok (u t) (v t) (ht t)
  refine ⟨E,_,_,fun t => ⟨F t,hF t⟩,specialize_in (a ++ p) M,?_⟩
  intro t q hq x
  change run (W t) (specialize_valid (a ++ p) M hq) _ = _
  rw [hT t hq]
  exact hFR t q x

/-- The program keeps the access charts selected before the recursive
equations. This permits changing the targets by a disjoint controller. -/
theorem write_slots (hd : Insert.Sep d) (hl : ∀ t, 0 < (d t).length)
    (E : Letter) (i j : Word) (he : ∀ f x, E.F f false (front i x) = front j (f false x))
    (R : τ → Letter) :
    ∃ (P Q : Letter), (∀ q, Q.F q = E.F (P.F q)) ∧
      (∀ q x, Q.F q false (front (i ++ d none) x) = front (j ++ d none) (q false x)) ∧
      (∀ t q x, Q.F q false (front (i ++ d (some t)) x) =
        front (j ++ d (some t)) (Insert.stack ((R t).F (P.F q)) false x)) := by
  let T := fun t => (R t).F
  have ht : ∀ t, Admissible (T t) := fun t => (R t).ok
  obtain ⟨hp,hf,_⟩ := Bridge.program hd hl ht
  refine ⟨⟨_,hp⟩, ⟨_,E.ok.substitute hp⟩, fun _ => rfl, ?_, ?_⟩
  · intro q x
    change E.F (Insert.program d T q) false _ = _
    rw [front_append, front_append, he, front_eq (d none), front_eq (d none), hf]
  · intro t q x
    change E.F (Insert.program d T q) false _ = _
    rw [front_append, front_append, he, front_eq (d (some t)), front_eq (d (some t))]
    exact congrArg (front j)
      ((Insert.solve_spec hd hl (fun t => (ht t).stack.family.target) q).1 (some t) false x)

/-- All the stored entries, evaluated at the final parameter, agree with
the actual original words at that parameter. -/
theorem recode (hd : Insert.Sep d) (hl : ∀ t, 0 < (d t).length)
    (W : τ → List Letter) (u v : τ → Word)
    (preserves : ∀ t q (hq : Insert.Valid q),
      (run (W t) hq) '' Set.range (front (u t)) = Set.range (front (v t))) :
    ∃ (Q : Letter) (i j : Word) (H : τ → Letter),
      (∀ q x, Q.F q false (front (i ++ d none) x) = front (j ++ d none) (q false x)) ∧
      (∀ t q x, Q.F q false (front (i ++ d (some t)) x) =
        front (j ++ d (some t)) (Insert.stack ((H t).F q) false x)) ∧
      (∀ t q (hq : Insert.Valid q) x,
        run (W t) (Q.ok.family.valid q hq) (front (u t) x) = front (v t) ((H t).F q false x)) := by
  obtain ⟨E,i,j,R,he,hr⟩ := normalize_tiles W u v [] preserves
  obtain ⟨P,Q,hQ,free,stack⟩ := write_slots hd hl E i j he R
  refine ⟨Q,i,j,fun t => ⟨_,(R t).ok.substitute P.ok⟩,free,stack,?_⟩
  intro t q hq x
  have e := hr t (P.F q) (P.ok.family.valid q hq) x
  have aux {f g : Insert.Pair} (e : f = g) (hf : Insert.Valid f) (hg : Insert.Valid g) :
      run (W t) hf = run (W t) hg := by subst g; rfl
  rw [aux (hQ q) _ (E.ok.family.valid _ (P.ok.family.valid _ hq))]
  exact e

#print axioms normalize_tiles
#print axioms write_slots
#print axioms recode
end
end K2179.Letters
