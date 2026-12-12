import K2047.Base

namespace K2047

private def letter : Option (A × Bool) → Symbol
  | none => .inr false
  | some p => .inl p

/-- The edge at the right end of a word does not cancel its first letter. -/
private def compatible : List (A × Bool) → Symbol → Prop
  | [], _ => True
  | p :: _, r => r ≠ .inl (p.1, !p.2)

private lemma non_cancel {p q : A × Bool} (h : p.1 = q.1 → p.2 = q.2) :
    (.inl p : Symbol) ≠ .inl (q.1, !q.2) := by
  rcases p with ⟨a,s⟩
  rcases q with ⟨b,t⟩
  change a = b → s = t at h
  simp
  intro hab
  simp [h hab]

/-- Read a reduced word from the final line, starting with its leftmost factor on
edge −1, then the next factor on edge −2, and so on. The action starts at the
other end of this block, immediately to the right of a blank. -/
private lemma walk (f : Gen) (h : follows f) (w : List (A × Bool))
    (hw : FreeGroup.IsReduced w) (x : Line)
    (hx : ∀ n : ℕ, x (Int.negSucc n) = letter w[n]?)
    (hr : compatible w (x 0)) :
    ∃ z : Line, z (-1) = .inr false ∧
      FreeGroup.lift f (FreeGroup.mk w) (.inl z) = .inl x := by
  induction w generalizing x with
  | nil => exact ⟨x, hx 0, rfl⟩
  | cons p l ih =>
    obtain ⟨a, s⟩ := p
    let y : Line := fun i => x (i - 1)
    have hy0 : y 0 = .inl (a,s) := hx 0
    have hy : ∀ n : ℕ, y (Int.negSucc n) = letter l[n]? := by
      intro n
      simpa only [y, Int.negSucc_sub_one, List.getElem?_cons_succ] using hx (n+1)
    have sides : FreeGroup.IsReduced l ∧ compatible l (y 0) ∧
        y (-1) ≠ .inl (a,!s) := by
      rw [hy0]
      cases l with
      | nil =>
        have he : y (-1) = .inr false := hy 0
        simp [he, compatible]
      | cons q r =>
        have he : y (-1) = .inl q := hy 0
        rw [he]
        obtain ⟨hab, hl⟩ := FreeGroup.isReduced_cons_cons.mp hw
        exact ⟨hl, non_cancel hab, non_cancel (fun e => (hab e.symm).symm)⟩
    obtain ⟨z,hz,hstep⟩ := ih sides.1 y hy sides.2.1
    refine ⟨z,hz,?_⟩
    rw [FreeGroup.lift_mk] at hstep
    rw [FreeGroup.lift_mk, List.map_cons, List.prod_cons, Homeomorph.mul_apply, hstep]
    cases s with
    | false =>
      change (f a).symm (.inl y) = .inl x
      apply (f a).symm_apply_eq.mpr
      exact (h.2 a x ⟨hy0, sides.2.2, hr⟩).symm
    | true =>
      change f a (.inl y) = .inl x
      rw [h.1 a y ⟨hy0, sides.2.2, hr⟩]
      simp [y]

/-- Every nonempty reduced word moves a line, independently of how the
homeomorphisms are completed away from their prescribed shift domains. -/
theorem faithful (f : Gen) (h : follows f) :
    Function.Injective (FreeGroup.lift f : Act) := by
  refine (injective_iff_map_eq_one _).2 ?_
  intro g hg
  apply FreeGroup.toWord_eq_nil_iff.mp
  have hr : FreeGroup.IsReduced g.toWord := FreeGroup.isReduced_toWord
  have hm : FreeGroup.lift f (FreeGroup.mk g.toWord) = 1 := by
    rw [FreeGroup.mk_toWord]
    exact hg
  cases he : g.toWord with
  | nil => rfl
  | cons p l =>
    rw [he] at hm hr
    let x : Line := fun i => match i with
      | .ofNat _ => .inr false
      | .negSucc n => letter (p :: l)[n]?
    obtain ⟨z,hz,heval⟩ := walk f h (p :: l) hr x (fun _ => rfl) (by simp [compatible, x])
    rw [hm, Homeomorph.one_apply] at heval
    have ee := congrFun (Sum.inl.inj heval) (-1)
    rw [hz] at ee
    change (.inr false : Symbol) = .inl p at ee
    cases ee

end K2047
