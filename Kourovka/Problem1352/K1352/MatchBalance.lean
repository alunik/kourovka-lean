import K1352.MatchHall

namespace K1352.Match

private theorem oneHole {D : Type} [Finite D] (R : D → Prop)
    (point : ∃! d, ¬ R d) (f : {d // R d} → D) (inj : Function.Injective f) :
    ∃! t : D, ¬ ∃ d, f d = t := by
  classical
  let := Fintype.ofFinite D
  obtain ⟨x, hx, only⟩ := point
  have gap : ∃ t, ¬ ∃ d, f d = t := by
    by_contra! h
    exact (Fintype.card_subtype_lt hx).not_ge (Fintype.card_le_of_surjective f h)
  obtain ⟨t, ht⟩ := gap
  let s : D → D := fun d => if hd : R d then f ⟨d,hd⟩ else t
  have hs : Function.Injective s := by
    intro a b hab
    dsimp only [s] at hab
    split at hab <;> rename_i ha <;> split at hab <;> rename_i hb
    · exact congrArg Subtype.val (inj hab)
    · exact (ht ⟨_,hab⟩).elim
    · exact (ht ⟨_,hab.symm⟩).elim
    · exact (only a ha).trans (only b hb).symm
  refine ⟨t, ht, fun t' ht' => ?_⟩
  obtain ⟨d, hd⟩ := hs.bijective_of_finite.2 t'
  dsimp only [s] at hd
  split at hd
  · exact (ht' ⟨_,hd⟩).elim
  · exact hd.symm

variable {U I : Type} (c e : U → Option I)

abbrev Out (i : I) := {u : U // c u = some i ∧ e u ≠ some i}
abbrev Into (i : I) := {u : U // c u ≠ some i ∧ e u = some i}
abbrev Change := {u : U // c u ≠ e u}

def enter {i : I} (p : Into c e i) : Change c e :=
  ⟨p.val, fun h => p.property.1 (h.trans p.property.2)⟩

def leave {i : I} (q : Out c e i) : Change c e :=
  ⟨q.val, fun h => q.property.2 (h.symm.trans q.property.1)⟩

theorem finite_out [Finite (Change c e)] (i : I) : Finite (Out c e i) :=
  Finite.of_injective (leave c e) fun _ _ h => Subtype.ext (congrArg (fun d : Change c e => d.val) h)

theorem finite_into [Finite (Change c e)] (i : I) : Finite (Into c e i) :=
  Finite.of_injective (enter c e) fun _ _ h => Subtype.ext (congrArg (fun d : Change c e => d.val) h)

/-- Each change has one incoming color and, except for the variable, one
    outgoing color. A family of injections consequently misses one entry. -/
theorem balance [Finite (Change c e)] (point : ∃! u, c u = none) (allE : ∀ u, e u ≠ none)
    (m : ∀ i, Out c e i → Into c e i) (inj : ∀ i, Function.Injective (m i)) :
    ∃ j : I, (∃! p : Into c e j, ¬ ∃ q, m j q = p) ∧
      ∀ i, i ≠ j → Function.Surjective (m i) := by
  classical
  let R : Change c e → Prop := fun d => c d.val ≠ none
  have uniq : ∃! d, ¬ R d := by
    obtain ⟨x, hx, h⟩ := point
    let d : Change c e := ⟨x, fun a => allE x (a.symm.trans hx)⟩
    exact ⟨d,fun r => r hx,fun y hy => Subtype.ext (h y.val (not_not.mp hy))⟩
  have step : ∀ d : {d // R d}, ∃ t : Change c e, ∃ (i : I) (q : Out c e i),
      d.val.val = q.val ∧ t = enter c e (m i q) := by
    intro d
    cases hc : c d.val.val with
    | none => exact (d.property hc).elim
    | some i =>
      let q : Out c e i := ⟨d.val.val, hc, fun h => d.val.property (hc.trans h.symm)⟩
      exact ⟨_, i, q, rfl, rfl⟩
  choose f hf using step
  have same {i j} {p : Into c e i} {r : Into c e j}
      (h : enter c e p = enter c e r) : i = j :=
    Option.some.inj (p.property.2.symm.trans
      ((congrArg (fun d : Change c e => e d.val) h).trans r.property.2))
  have hfi : Function.Injective f := by
    intro a b eq
    obtain ⟨i,q,hq,ha⟩ := hf a
    obtain ⟨j,r,hr,hb⟩ := hf b
    have h := ha.symm.trans (eq.trans hb)
    have h' := same h
    subst j
    have qr : q = r := inj i (Subtype.ext (congrArg (fun d : Change c e => d.val) h))
    exact Subtype.ext (Subtype.ext (hq.trans ((congrArg Subtype.val qr).trans hr.symm)))
  have iff : ∀ i (p : Into c e i), (∃ d, f d = enter c e p) ↔ ∃ q, m i q = p := by
    intro i p
    constructor
    · rintro ⟨d,hd⟩
      obtain ⟨j,q,_,ht⟩ := hf d
      have h := ht.symm.trans hd
      have ij := same h
      subst j
      exact ⟨q,Subtype.ext (congrArg (fun d : Change c e => d.val) h)⟩
    · rintro ⟨q,rfl⟩
      let d : {d // R d} := ⟨leave c e q, by change c q.val ≠ none; simp [q.property.1]⟩
      obtain ⟨j,r,hr,ht⟩ := hf d
      change q.val = r.val at hr
      have ij : i = j := Option.some.inj
        (q.property.1.symm.trans ((congrArg c hr).trans r.property.1))
      subst j
      have qr : q = r := Subtype.ext hr
      subst r
      exact ⟨d,ht⟩
  obtain ⟨z,hz,unique⟩ := oneHole R uniq f hfi
  cases ej : e z.val with
  | none => exact (allE z.val ej).elim
  | some j =>
    let p : Into c e j := ⟨z.val,fun hc => z.property (hc.trans ej.symm),ej⟩
    have ep : enter c e p = z := rfl
    refine ⟨j, ⟨p,fun h => hz ((iff j p).mpr h),?_⟩,?_⟩
    · intro r hr
      have er := unique (enter c e r) (fun h => hr ((iff j r).mp h))
      exact Subtype.ext (congrArg (fun d : Change c e => d.val) er)
    · intro i hij r
      apply (iff i r).mp
      by_contra hn
      exact hij (same ((unique _ hn).trans ep.symm))

end K1352.Match
