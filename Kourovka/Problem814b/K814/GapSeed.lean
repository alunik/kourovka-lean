import K814.Realize
import K814.Lex
import K814.Truncate

namespace K814

variable {G : Type} [Group G]

/-- Give the integral coordinate a new level above the original series. -/
theorem extraTop {R : G → G → Prop} (s : ISeries R) :
    ∃ q : G × Multiplicative ℤ → G × Multiplicative ℤ → Prop, ISeries q ∧
      (∀ x y : G, q (x,1) (y,1) ↔ R x y) ∧
      ∀ x : G, q (x,1) (1,Multiplicative.ofAdd 1) ∧
        ¬ q (1,Multiplicative.ofAdd 1) (x,1) := by
  let f := MonoidHom.snd G (Multiplicative ℤ)
  let g := MonoidHom.fst G (Multiplicative ℤ)
  have hj : ∀ x, f x = 1 → g x = 1 → x = 1 := fun _ hx hy => Prod.ext hy hx
  refine ⟨_, lex_series int_series s f g hj, ?_, ?_⟩
  · intro x y
    simp [lexRel, f, g]
  · intro x
    have hn : (Multiplicative.ofAdd (1 : ℤ)) ≠ 1 := (show (1 : ℤ) ≠ 0 from one_ne_zero)
    simp [lexRel, f, g, hn]

/-- The quotient at b keeps all levels from b upwards. Within its kernel,
the integral factor sits above the original lower levels. -/
theorem dense_of_ext (h : LN G) (s : ISeries (R (G := G))) (e : Extends G)
    (a b : G) (hab : R a b) (hba : ¬ R b a) :
    ∃ z : G, R a z ∧ ¬ R z a ∧ R z b ∧ ¬ R b z := by
  have hb : b ≠ 1 := by
    rintro rfl
    exact hba (s.bot a)
  obtain ⟨U, inst, p, f, sp, ker, keep, _⟩ := truncate s b hb
  obtain ⟨q, sq, qeq, qtop⟩ := extraTop s
  let F := f.comp (MonoidHom.fst G (Multiplicative ℤ))
  let g := MonoidHom.id (G × Multiplicative ℤ)
  let r := lexRel p q F g
  have sr : ISeries r := lex_series sp sq F g (fun _ _ hg => hg)
  have low {x y : G × Multiplicative ℤ} (hy : F y = 1) :
      r x y ↔ F x = 1 ∧ q x y := by
    simp only [r, lexRel, ite_eq_left hy]
    exact Iff.rfl
  have high {x y : G × Multiplicative ℤ} (hy : F y ≠ 1) :
      r x y ↔ p (F x) (F y) := by
    simp only [r, lexRel, ite_eq_right hy]
  have orig (x y : G) : r (x,1) (y,1) ↔ R x y := by
    by_cases hy : f y = 1
    · rw [low (show F (y,1) = 1 from hy), qeq]
      exact ⟨And.right, fun hr => ⟨(ker x).mpr (fun hbx => (ker y).mp hy
        (s.trans hbx hr)), hr⟩⟩
    · exact (high (show F (y,1) ≠ 1 from hy)).trans (keep x y hy)
  let A := Subgroup.closure ({a,b} : Set G)
  have hA : A.FG := (Subgroup.fg_iff _).mpr ⟨{a,b}, rfl, by simp⟩
  let a' : A := ⟨a, Subgroup.subset_closure (by simp)⟩
  let b' : A := ⟨b, Subgroup.subset_closure (by simp)⟩
  obtain ⟨z, _, mark⟩ := realize_mark h e r sr orig A hA
  let u : G × Multiplicative ℤ := (1, Multiplicative.ofAdd 1)
  have hu : F u = 1 := map_one f
  have ha : F (a,1) = 1 := (ker a).mpr hba
  have hb' : F (b,1) ≠ 1 := fun he => (ker b).mp he (s.refl _)
  refine ⟨z, (mark a').2.mpr ((low hu).mpr ⟨ha, (qtop a).1⟩), ?_, ?_, ?_⟩
  · intro hza
    exact (qtop a).2 ((low ha).mp ((mark a').1.mp hza)).2
  · apply (mark b').1.mpr
    apply (high hb').mpr
    change p (F u) (F (b,1))
    rw [hu]
    exact sp.bot _
  · intro hbz
    exact hb' ((low hu).mp ((mark b').2.mp hbz)).1

theorem seed_of_ext (h : LN G) (s : ISeries (R (G := G))) (e : Extends G) :
    ∃ a b : G, a ≠ 1 ∧ R a b ∧ ¬ R b a := by
  obtain ⟨q, sq, qeq, qtop⟩ := extraTop s
  obtain ⟨b, _, mark⟩ := realize_mark h e q sq qeq ⊥ Subgroup.FG.bot
  have hb : ¬ R b 1 := fun h' => (qtop 1).2 ((mark 1).1.mp h')
  obtain ⟨a, _, ha, hab, hba⟩ := dense_of_ext h s e 1 b (s.bot b) hb
  exact ⟨a, b, fun he => ha (he ▸ s.refl _), hab, hba⟩

end K814
