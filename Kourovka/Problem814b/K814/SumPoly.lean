import K814.Polynomial

/-! # Discrete antiderivatives and uniqueness on the integral lattice -/

namespace K814

/-- Adjoin a distinguished integer argument to a family of rational variables. -/
def sv {X J : Type} (v : J → X → ℚ) : Option J → (ℤ × X) → ℚ
  | none => fun p => p.1
  | some j => fun p => v j p.2

section Summation
variable {X J : Type} {v : J → X → ℚ}

/-- Separate powers of the first variable from the polynomial coefficients. -/
private inductive Separated (v : J → X → ℚ) : (ℤ × X → ℚ) → Prop
  | term (n : ℕ) (a : X → ℚ) (ha : Pol v a) :
      Separated v (fun p => (p.1 : ℚ) ^ n * a p.2)
  | add {f g} : Separated v f → Separated v g → Separated v (fun p => f p + g p)

private theorem sep_mul_term {f : ℤ × X → ℚ} (hf : Separated v f)
    (n : ℕ) (a : X → ℚ) (ha : Pol v a) :
    Separated v (fun p => f p * ((p.1 : ℚ) ^ n * a p.2)) := by
  induction hf with
  | term m b hb =>
    convert Separated.term (m + n) (fun x => b x * a x) (hb.mul ha) using 1
    funext p
    simp only [pow_add]
    ring
  | add _ _ ih ik =>
    simp only [add_mul]
    exact .add ih ik

private theorem sep_mul {f g : ℤ × X → ℚ} (hf : Separated v f) (hg : Separated v g) :
    Separated v (fun p => f p * g p) := by
  induction hg with
  | term n a ha => exact sep_mul_term hf n a ha
  | add _ _ ih ik =>
    simp only [mul_add]
    exact .add ih ik

private theorem separate {g : ℤ × X → ℚ} (h : Pol (sv v) g) : Separated v g := by
  induction h with
  | const c => simpa using Separated.term 0 _ (Pol.const (v := v) c)
  | var j =>
    cases j with
    | none => simpa [sv] using Separated.term 1 _ (Pol.const (v := v) 1)
    | some j => simpa [sv] using Separated.term 0 _ (Pol.var (v := v) j)
  | add _ _ ih ik => exact .add ih ik
  | mul _ _ ih ik => exact sep_mul ih ik

private theorem pol_eval {g : X → ℚ} (hg : Pol v g) (p : Polynomial ℚ) :
    Pol v (fun x => p.eval (g x)) := by
  induction p using Polynomial.induction_on with
  | C a => simpa using Pol.const (v := v) a
  | add _ _ ih ik => simpa only [Polynomial.eval_add] using ih.add ik
  | monomial n a ih =>
    simpa only [pow_succ, ← mul_assoc, Polynomial.eval_mul, Polynomial.eval_X] using ih.mul hg

private theorem pol_second {g : X → ℚ} (hg : Pol v g) :
    Pol (sv v) (fun p => g p.2) :=
  hg.subst Prod.snd (fun j => Pol.var (v := sv v) (some j))

/-- The Bernoulli polynomial of degree n+1 divided by n+1 is a discrete
primitive of the nth power, with the identity valid also at negative integers. -/
private theorem primitive {g : ℤ × X → ℚ} (hg : Separated v g) :
    ∃ F : ℤ × X → ℚ, Pol (sv v) F ∧
      ∀ t : ℤ, ∀ x : X, F (t + 1, x) - F (t, x) = g (t, x) := by
  induction hg with
  | term n a ha =>
    let P := Polynomial.bernoulli (n + 1)
    let d : ℚ := (n : ℚ) + 1
    have hd : d ≠ 0 := by unfold d; positivity
    have ht : Pol (sv v) (fun p => (p.1 : ℚ)) := Pol.var (v := sv v) none
    refine ⟨_, ((pol_eval ht P).mul (Pol.const d⁻¹)).mul (pol_second ha), ?_⟩
    intro t x
    simp only [P, Int.cast_add, Int.cast_one, add_comm (t : ℚ) 1,
      Polynomial.bernoulli_eval_one_add, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    unfold d at hd ⊢
    field_simp
    ring
  | add _ _ ih ik =>
    obtain ⟨F, hF, eF⟩ := ih
    obtain ⟨K, hK, eK⟩ := ik
    refine ⟨_, hF.add hK, ?_⟩
    intro t x
    linarith only [eF t x, eK t x]

/-- A sequence with polynomial initial value and first difference is polynomial
jointly in its integer index and the original variables. -/
theorem pol_rec (f : ℤ → X → ℚ)
    (h : Pol (sv v) (fun p => f (p.1 + 1) p.2 - f p.1 p.2))
    (h₀ : Pol v (f 0)) : Pol (sv v) (fun p => f p.1 p.2) := by
  obtain ⟨F, hF, eF⟩ := primitive (separate h)
  have hzero : Pol v (fun x => F (0, x)) := by
    apply hF.subst (fun x => (0, x))
    rintro (_ | j)
    · simpa [sv] using Pol.const (v := v) 0
    · exact Pol.var j
  have eqn (t : ℤ) (x : X) : f t x = F (t, x) + (f 0 x - F (0, x)) := by
    induction t using Int.induction_on with
    | zero => ring
    | succ n ih => linarith only [ih, eF n x]
    | pred n ih =>
      have e := eF (-(n : ℤ) - 1) x
      simp only [sub_add_cancel] at e
      linarith only [ih, e]
  convert hF.add (pol_second (h₀.sub hzero)) using 1
  exact funext fun p => eqn p.1 p.2

end Summation

section Uniqueness

variable {J : Type} {f g : (J → ℚ) → ℚ}

private theorem finiteVariables (h : Pol (fun j x => x j) f) :
    ∃ S : Set J, S.Finite ∧ ∀ x y : J → ℚ, Set.EqOn x y S → f x = f y := by
  induction h with
  | const c => exact ⟨∅, Set.finite_empty, fun _ _ _ => rfl⟩
  | var i => exact ⟨{i}, Set.finite_singleton i, fun _ _ h => h (Set.mem_singleton i)⟩
  | add _ _ ih ik =>
    obtain ⟨S, hs, d⟩ := ih
    obtain ⟨T, ht, e⟩ := ik
    exact ⟨S ∪ T, hs.union ht, fun x y h =>
      congrArg₂ (· + ·) (d x y (h.mono Set.subset_union_left))
        (e x y (h.mono Set.subset_union_right))⟩
  | mul _ _ ih ik =>
    obtain ⟨S, hs, d⟩ := ih
    obtain ⟨T, ht, e⟩ := ik
    exact ⟨S ∪ T, hs.union ht, fun x y h =>
      congrArg₂ (· * ·) (d x y (h.mono Set.subset_union_left))
        (e x y (h.mono Set.subset_union_right))⟩

/-- Vary one coordinate while fixing all other entries. -/
private theorem oneVariable [DecidableEq J] (h : Pol (fun j x => x j) f) (x : J → ℚ) (j : J) :
    ∃ p : Polynomial ℚ, ∀ t : ℚ, p.eval t = f (Function.update x j t) := by
  induction h with
  | const c => exact ⟨Polynomial.C c, by simp⟩
  | var i =>
    by_cases hij : i = j
    · subst i
      exact ⟨Polynomial.X, by simp⟩
    · exact ⟨Polynomial.C (x i), by simp [Function.update_of_ne hij]⟩
  | add _ _ ih ik =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := ik
    exact ⟨p + q, by simp [hp, hq]⟩
  | mul _ _ ih ik =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := ik
    exact ⟨p * q, by simp [hp, hq]⟩

/-- The lattice determines a polynomial function even if its variable family
is infinite. First allow a finite set of coordinates to be rational. -/
theorem pol_ext (hf : Pol (fun j x => x j) f) (hg : Pol (fun j x => x j) g)
    (he : ∀ x : J → ℤ, f (fun j => x j) = g (fun j => x j)) : f = g := by
  classical
  have eqOutside (S : Set J) (hS : S.Finite) (x : J → ℚ)
      (hx : ∀ j ∉ S, ∃ z : ℤ, x j = z) : f x = g x := by
    induction S, hS using Set.Finite.induction_on generalizing x with
    | empty =>
      choose z hz using fun j => hx j (by simp)
      have h : x = fun j => (z j : ℚ) := funext hz
      rw [h]
      exact he z
    | @insert j S _ _ ih =>
      obtain ⟨p, hp⟩ := oneVariable hf x j
      obtain ⟨q, hq⟩ := oneVariable hg x j
      have epq : p = q := by
        apply Polynomial.eq_of_infinite_eval_eq
        have inf : (Set.range (fun z : ℤ => (z : ℚ))).Infinite :=
          Set.infinite_range_of_injective (by
            intro a b h
            change (a : ℚ) = (b : ℚ) at h
            exact_mod_cast h)
        refine inf.mono ?_
        rintro _ ⟨z, rfl⟩
        change p.eval (z : ℚ) = q.eval (z : ℚ)
        rw [hp, hq]
        apply ih
        intro i hi
        by_cases hij : i = j
        · subst i
          exact ⟨z, Function.update_self _ _ _⟩
        · rw [Function.update_of_ne hij]
          exact hx i (by simp [hij, hi])
      have e := congrArg (Polynomial.eval (x j)) epq
      simpa only [hp, hq, Function.update_eq_self] using e
  obtain ⟨S, hS, d⟩ := finiteVariables (hf.sub hg)
  funext x
  let y : J → ℚ := fun j => if j ∈ S then x j else 0
  have hy : f y = g y :=
    eqOutside S hS y fun j hj => ⟨0, by simp [y, hj]⟩
  have heq : Set.EqOn x y S := fun j hj => by simp [y, hj]
  exact sub_eq_zero.mp ((d x y heq).trans (sub_eq_zero.mpr hy))

end Uniqueness

end K814
