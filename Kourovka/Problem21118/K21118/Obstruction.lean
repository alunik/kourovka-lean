import Mathlib

/-! The four disjoint sets obstructing invariant probability in any group
containing two free generators. -/

set_option autoImplicit false

namespace K21118

variable {K : Type*} [Group K]

/-- Write each element using the chosen representative of its right coset. -/
private theorem coordinates (f : FreeGroup Bool →* K) (hf : Function.Injective f) :
    ∃ r : K → FreeGroup Bool, ∀ w x, r (f w * x) = w * r x := by
  let q : K → Quotient (QuotientGroup.rightRel f.range) :=
    Quotient.mk (QuotientGroup.rightRel f.range)
  have rep (x : K) : ∃ w, f w = x * (q x).out⁻¹ := by
    change x * (q x).out⁻¹ ∈ f.range
    apply QuotientGroup.rightRel_apply.mp
    exact Quotient.exact (Quotient.out_eq (q x))
  choose r hr using rep
  refine ⟨r, fun w x => hf ?_⟩
  have hq : q (f w * x) = q x := by
    symm
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    exact ⟨w, by simp⟩
  rw [hr, hq, map_mul, hr, mul_assoc]

private def starts (r : K → FreeGroup Bool) (a b : Bool) : Set K :=
  {x | (r x).toWord.head? = some (a, b)}

omit [Group K] in
private theorem separate (r : K → FreeGroup Bool) {a b c d : Bool}
    (h : (a,b) ≠ (c,d)) : Disjoint (starts r a b) (starts r c d) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact h (Option.some.inj (Eq.trans (Eq.symm hx) hy))

private theorem translate (f : FreeGroup Bool →* K) (r : K → FreeGroup Bool)
    (hr : ∀ w x, r (f w * x) = w * r x) (a : Bool) :
    (fun x => f (FreeGroup.of a) * x) '' starts r a false = (starts r a true)ᶜ := by
  have addLetter (b : Bool) (x : K) (hx : x ∉ starts r a (!b)) :
      f (FreeGroup.mk [(a,b)]) * x ∈ starts r a b := by
    change (r x).toWord.head? ≠ some (a, !b) at hx
    change (r (f (FreeGroup.mk [(a,b)]) * x)).toWord.head? = some (a,b)
    rw [hr, FreeGroup.toWord_mk_mul_eq, ite_eq_right hx]
    rfl
  have neg : FreeGroup.mk [(a,false)] = (FreeGroup.of a)⁻¹ := rfl
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ hx
    change (r y).toWord.head? = some (a, false) at hy
    change (r (f (FreeGroup.mk [(a,true)]) * y)).toWord.head? = some (a, true) at hx
    rw [hr, FreeGroup.toWord_mk_mul_eq, Bool.not_true, ite_eq_left hy] at hx
    obtain ⟨l, hl⟩ := List.head?_eq_some_iff.mp hy
    rw [hl, List.tail_cons] at hx
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp hx
    have red := FreeGroup.isReduced_toWord (x := r y)
    rw [hl, ht, FreeGroup.isReduced_cons_cons] at red
    exact Bool.false_ne_true (red.1 rfl)
  · intro hx
    refine ⟨_, addLetter false x hx, ?_⟩
    rw [neg, map_inv]
    exact mul_inv_cancel_left _ _

/-- The obstruction is valid in all universes, including for uncountable K. -/
theorem no_mean (f : FreeGroup Bool →* K) (hf : Function.Injective f) :
    ¬ ∃ μ : Set K → ℝ,
          (∀ s : Set K, 0 ≤ μ s) ∧
          μ Set.univ = 1 ∧
          (∀ s t : Set K, Disjoint s t → μ (s ∪ t) = μ s + μ t) ∧
          (∀ (g : K) (s : Set K), μ ((fun x => g * x) '' s) = μ s) := by
  rintro ⟨μ, hpos, hone, hadd, hleft⟩
  obtain ⟨r, hr⟩ := coordinates f hf
  let pair (a : Bool) := starts r a true ∪ starts r a false
  have total (a : Bool) : μ (pair a) = 1 := by
    have hinv := hleft (f (FreeGroup.of a)) (starts r a false)
    rw [translate f r hr a] at hinv
    unfold pair
    rw [hadd (starts r a true) (starts r a false) (separate r (by simp)), ← hinv, ← hadd _ _ disjoint_compl_right,
      Set.union_compl_self, hone]
  have hd : Disjoint (pair true) (pair false) := by
    unfold pair
    simp only [Set.disjoint_union_left, Set.disjoint_union_right]
    exact ⟨⟨separate r (by decide), separate r (by decide)⟩,
      ⟨separate r (by decide), separate r (by decide)⟩⟩
  have h := hadd (pair true ∪ pair false) _ disjoint_compl_right
  rw [Set.union_compl_self, hone, hadd _ _ hd, total, total] at h
  linarith [hpos (pair true ∪ pair false)ᶜ]

end K21118
