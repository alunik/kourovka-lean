import K1352.SCLaw

namespace K1352

variable {A I : Type} [AddCommGroup A] {T : I → Theory}

theorem Realized.model {C : Theory} (h : Realized A C) :
    Nonempty (Model C A) := by
  obtain ⟨w,hw⟩ := h
  exact ⟨⟨fun i v => (w i).eval (· + ·) (-·) v, hw⟩⟩

private theorem two_of_cover {i j : I} (h : ∀ k : I, k = i ∨ k = j) :
    ∃ f : I → Fin 2, Function.Injective f := by
  classical
  refine ⟨fun k => if k = i then 0 else 1, ?_⟩
  intro x y hxy
  by_cases hx : x = i <;> by_cases hy : y = i
  · exact hx.trans hy.symm
  · simp [hx, hy] at hxy
  · simp [hx, hy] at hxy
  · exact ((h x).resolve_left hx).trans ((h y).resolve_left hy).symm

/-- If the generated group variety is trivial, at least one individual
presentation must force the carrier to have at most one element. -/
private theorem collapsed_block (h0 : Noncollapse) (h : JointLaw T 0) :
    ∃ i, ∀ X : Type, Model (T i) X → Subsingleton X := by
  classical
  by_contra hn
  apply h0 T _ h
  intro i
  by_contra hi
  apply hn
  refine ⟨i, ?_⟩
  intro X M
  exact not_nontrivial_iff_subsingleton.mp (fun hX => hi ⟨X,hX,⟨M⟩⟩)

/-- The degenerate case also works on empty carriers, as there are
then no assignments of the variables. -/
private theorem trivial_bound (h0 : Noncollapse) (h : AbsoluteBasis A T)
    (hl : JointLaw T 0) : ∃ f : I → Fin 2, Function.Injective f := by
  obtain ⟨i,hi⟩ := collapsed_block h0 hl
  let U : Set I := {k | k = i}
  have hu : InterpretsGroup A (fun k : U => T k.val) := by
    refine ⟨.var false, .var (), ?_⟩
    intro l r _ X M v
    exact (hi X (M ⟨i,rfl⟩)).allEq _ _
  exact two_of_cover (i := i) (j := i) (fun k => Or.inl (h.minimal U hu k))

/-- For a finite nontrivial group the presentations below it each
have a common finite nontrivial model, given by their group terms. -/
private theorem positive_bound [Finite A] (e : Extraction) (h : AbsoluteBasis A T)
    {d : ℕ} (hd : 0 < d) (he : AddMonoid.exponent A = d+1)
    (hl : JointLaw T d) : ∃ f : I → Fin 2, Function.Injective f := by
  have hA : Nontrivial A := by
    by_contra hn
    have hs := not_nontrivial_iff_subsingleton.mp hn
    have hone : AddMonoid.exponent A ∣ 1 :=
      AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero (fun x => hs.allEq _ _)
    have hle := Nat.le_of_dvd Nat.one_pos hone
    omega
  obtain ⟨i,j,hij⟩ := e T d hd
    (fun k => ⟨A, hA, inferInstance, (h.below k).model⟩) hl
  exact two_of_cover (i := i) (j := j)
    (h.minimal {k | k = i ∨ k = j} (hij.interprets he hd))

/-- Reduction of the full absolute-basis assertion to extraction in a
disjoint union and the noncollapse of the union of nontrivial theories. -/
theorem of_extraction (e : Extraction) (h0 : Noncollapse) : Kourovka1352 := by
  intro A _ _ I T h
  obtain ⟨d,he⟩ := Nat.exists_eq_succ_of_ne_zero
    (AddMonoid.exponent_ne_zero_of_finite (G := A))
  have hl := h.generates.joint he
  by_cases hd : d = 0
  · subst d
    exact trivial_bound h0 h hl
  · exact positive_bound e h (Nat.pos_of_ne_zero hd) he hl

end K1352
