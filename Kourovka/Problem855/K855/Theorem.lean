import K855.Cancel

/-! Unique ordered decompositions in the extension monoid. -/
noncomputable section
namespace K855
universe u

private theorem small_prod {l : List QVar.{u}} (h : ∀ X ∈ l, Indecomposable X) :
    Small l.prod := by
  induction l with
  | nil => exact small_one
  | cons x l ih =>
    rw [List.prod_cons]
    exact small_mul (h x (by simp)).1 (ih fun y hy => h y (by simp [hy]))

theorem factor_exists (A : QVar.{u}) (ha : Small A) :
    ∃ l, Factorization A l := by
  induction A using WellFounded.induction (measure (fun a : QVar.{u} => grade a)).wf with
  | h A ih =>
    by_cases hu : A = 1
    · exact ⟨[], by simp [Factorization, hu]⟩
    by_cases hind : Indecomposable A
    · exact ⟨[A], by simp [Factorization, hind]⟩
    have hn : ¬ ∀ B C : QVar.{u}, Small B → Small C → B*C = A → B = 1 ∨ C = 1 :=
      fun hh => hind ⟨ha, hu, hh⟩
    push Not at hn
    obtain ⟨B, C, hb, hc, e, nb, nc⟩ := hn
    have lb : grade B < grade A := e ▸ grade_left hb hc nc
    have lc : grade C < grade A := by
      rw [← e]
      exact grade_right (q_ne nb) hb hc
    obtain ⟨l,hl,el⟩ := ih B lb hb
    obtain ⟨r,hr,er⟩ := ih C lc hc
    refine ⟨l ++ r, ?_, by rw [List.prod_append, el, er, e]⟩
    intro x hx
    exact (List.mem_append.mp hx).elim (hl x) (hr x)

private theorem eq_nil_of_prod_one {l : List QVar.{u}}
    (h : ∀ X ∈ l, Indecomposable X) (e : l.prod = 1) : l = [] := by
  cases l with
  | nil => rfl
  | cons x l =>
    rw [List.prod_cons] at e
    exact ((h x (by simp)).2.1 (left_unit_of_mul e)).elim


theorem factors_unique (l r : List QVar.{u}) (hl : ∀ X ∈ l, Indecomposable X)
    (hr : ∀ X ∈ r, Indecomposable X) (e : l.prod = r.prod) : l = r := by
  induction l using List.reverseRecOn generalizing r with
  | nil => exact (eq_nil_of_prod_one hr e.symm).symm
  | append_singleton l x ih =>
    induction r using List.reverseRecOn with
    | nil => exact eq_nil_of_prod_one hl e
    | append_singleton r y _ =>
      have hl' : ∀ X ∈ l, Indecomposable X := fun X hx => hl X (by simp [hx])
      have hr' : ∀ X ∈ r, Indecomposable X := fun X hx => hr X (by simp [hx])
      rw [List.prod_append, List.prod_singleton, List.prod_append, List.prod_singleton] at e
      obtain ⟨eq, hxy⟩ := cancel_atoms (small_prod hl') (small_prod hr')
        (hl x (by simp)) (hr y (by simp)) e
      rw [ih r hl' hr' eq, hxy]

/-- Olshanskii's problem 8.55. The empty word represents the trivial class. -/
theorem kourovka_8_55 : FreeSmall.{u} := by
  refine ⟨small_one, fun _ _ => small_mul, ?_⟩
  intro A h
  obtain ⟨l,hl⟩ := factor_exists A h
  exact ⟨l,hl,fun r hr => factors_unique r l hr.1 hl.1 (hr.2.trans hl.2.symm)⟩

end K855

