import K55.ArrayReduce

/-! Reduction to simple semilinear data while retaining infinitely many arrays. -/

namespace K55.ArrayData
open Module

variable {K : Type} [Field K] {R : Subring K} [IsNoetherianRing R] [IsFractionRing R K]
  {α β : K ≃+* K} {m : ℕ} {q : K} {c e : ℕ → K} {A : Set ℕ}
  {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (D : ArrayData R α β m q c e A V)

include D

omit [IsNoetherianRing R] [IsFractionRing R K] [FiniteDimensional K V] in
lemma nontrivial (hA : A.Nonempty) : Nontrivial V := by
  obtain ⟨n,hn⟩ := hA
  obtain ⟨h,hh⟩ := D.survives n hn
  exact ⟨⟨D.w n h,0,hh⟩⟩

/-- A proper invariant subspace either captures infinitely many arrays or
the quotient sees infinitely many. Each choice strictly decreases dimension. -/
private theorem decrease (hA : A.Infinite) (hs : ¬D.Simple) :
    ∃ B : Set ℕ, B ⊆ A ∧ B.Infinite ∧
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module K W) (_ : FiniteDimensional K W),
        finrank K W < finrank K V ∧ Nonempty (ArrayData R α β m q c e B W) := by
  unfold Simple at hs
  push Not at hs
  obtain ⟨U,hp,hq,h0,h1⟩ := hs
  let B := {n ∈ A | ∃ h, U.mkQ (D.w n h) ≠ 0}
  have hb : B ⊆ A := fun _ hn => hn.1
  by_cases hi : B.Infinite
  · have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr h0
    have hlt : finrank K (V ⧸ U) < finrank K V := by
      have hpos := finrank_pos (R := K) (M := U)
      have hdim := U.finrank_quotient_add_finrank
      omega
    exact ⟨B,hb,hi,V ⧸ U,inferInstance,inferInstance,inferInstance,hlt,
      ⟨D.projection hp hq hb (fun _ hn => hn.2)⟩⟩
  · have hs' : A \ B ⊆ A := Set.sdiff_subset
    have hval : ∀ n ∈ A \ B, ∀ h, D.w n h ∈ U := by
      intro n hn h
      rw [← U.ker_mkQ, LinearMap.mem_ker]
      exact not_not.mp fun he => hn.2 ⟨hn.1,h,he⟩
    exact ⟨A \ B,hs',hA.sdiff (not_not.mp hi),U,inferInstance,inferInstance,inferInstance,
      Submodule.finrank_lt h1,⟨D.restriction hp hq hs' hval⟩⟩

/-- A common simple subquotient retaining infinitely many arrays and all scalar data. -/
theorem simple_subquotient (hA : A.Infinite) :
    ∃ B : Set ℕ, B ⊆ A ∧ B.Infinite ∧
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module K W) (_ : FiniteDimensional K W)
        (D' : ArrayData R α β m q c e B W), D'.Simple := by
  suffices ∀ n : ℕ, finrank K V = n →
    ∃ B : Set ℕ, B ⊆ A ∧ B.Infinite ∧
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module K W) (_ : FiniteDimensional K W)
        (D' : ArrayData R α β m q c e B W), D'.Simple from this _ rfl
  intro n hn
  induction n using Nat.strong_induction_on generalizing A V with
  | h n ih =>
    by_cases hs : D.Simple
    · exact ⟨A,Set.Subset.rfl,hA,V,inferInstance,inferInstance,inferInstance,D,hs⟩
    obtain ⟨B,hb,hi,W,hW,kW,dW,hlt,⟨D'⟩⟩ := D.decrease hA hs
    rw [hn] at hlt
    obtain ⟨C,hc,hi',rest⟩ := ih _ hlt D' hi rfl
    exact ⟨C,hc.trans hb,hi',rest⟩

end K55.ArrayData
