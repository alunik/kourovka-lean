import K1352.Rules
import K1352.SumShear

namespace K1352.Forest
variable {I X Y : Type} {T : I → Theory} {F : Forest T X} {j : I} {β : X → X}
variable (m : F.Matching β j)

/-- Compute a singleton valuation in order of the original heights. -/
theorem Matching.native (B : Model (T j) Y) (b r : Y) :
    ∃ f : X → Y, Pres (F.m j) B f ∧ F.Fixed j b f ∧
      m.Rules b f (F.v 0) ∧ f (F.v 0) = r := by
  classical
  let step (x : X) (g : X → Y) :=
    (F.root x).elim r fun i =>
      if i = j then F.lift j B g x
      else if hu : F.supported x {0} ∧ ¬ F.ground x then
        if F.root (β x) = some i then b else g (m.partner i ⟨x,hu⟩).val
      else b
  have dep : ∀ x a a', (∀ z, F.ht z < F.ht x → a z = a' z) → step x a = step x a' := by
    intro x a a' he
    unfold step
    cases hx : F.root x with
    | none => rfl
    | some i =>
      simp only [Option.elim_some]
      by_cases hij : i = j
      · subst i
        simp only [ite_true]
        apply F.det hx (F.lift_pres j B a) (F.lift_pres j B a')
        intro z hz
        rw [F.lift_at _ _ _ (F.alien hx hz), F.lift_at _ _ _ (F.alien hx hz)]
        exact he z (F.lower hz)
      · simp only [ite_eq_right hij]
        split
        · rename_i hu
          split
          · rfl
          · rename_i hβ
            exact he _ (m.forward i hij ⟨x,hu⟩ hx hβ).2.2
        · rfl
  obtain ⟨f,hf⟩ := triangular b F.ht step dep
  refine ⟨f,?_,?_,?_,?_⟩
  · have eq : f = F.lift j B f := by
      funext x
      by_cases hr : F.root x = some j
      · exact (hf x).trans (by simp [step,hr])
      · exact (F.lift_at j B f hr).symm
    rw [eq]
    exact F.lift_pres j B f
  · intro x hx hr
    cases hc : F.root x with
    | none =>
      obtain ⟨n,rfl⟩ := F.isVar x hc
      exact False.elim ((F.var_support n ∅).mp hx)
    | some i =>
      have hij : i ≠ j := fun e => hr (hc.trans (congrArg some e))
      exact (hf x).trans (by simp [step,hc,hij,hx])
  · intro i hij u hu
    simp only [F.sum_real_self]
    constructor
    · intro hr
      exact (hf u.val).trans (by simp [step,hu,hij,u.property,hr])
    · intro hr
      exact (hf u.val).trans (by simp [step,hu,hij,u.property,hr])
  · exact (hf _).trans (by simp [step,F.vroot])

/-- All singleton values are forced by the free input, model, and point. -/
theorem Matching.agree {B : Model (T j) Y} {b : Y} {f g : X → Y}
    (hf : Pres (F.m j) B f) (hg : Pres (F.m j) B g)
    (hf0 : F.Fixed j b f) (hg0 : F.Fixed j b g)
    (hf1 : m.Rules b f (F.v 0)) (hg1 : m.Rules b g (F.v 0))
    (he : f (F.v 0) = g (F.v 0)) {x : X} (hx : F.supported x {0}) : f x = g x := by
  classical
  induction x using (measure F.ht).wf.induction with
  | h x ih =>
    cases hr : F.root x with
    | none =>
      obtain ⟨n,rfl⟩ := F.isVar x hr
      have hn : n = 0 := (F.var_support n _).mp hx
      rw [hn]
      exact he
    | some i =>
      by_cases hij : i = j
      · subst i
        exact F.det hr hf hg fun z hz => ih z (F.lower hz) (F.kid_support hx hz)
      have alien : F.root x ≠ some j := fun e => hij (Option.some.inj (hr.symm.trans e))
      by_cases const : F.ground x
      · exact (hf0 x const alien).trans (hg0 x const alien).symm
      let u : F.Unary := ⟨x,hx,const⟩
      have rf := hf1 i hij u hr
      have rg := hg1 i hij u hr
      simp only [F.sum_real_self] at rf rg
      by_cases hb : F.root (β u.val) = some i
      · exact (rf.1 hb).trans (rg.1 hb).symm
      · exact (rf.2 hb).trans ((ih (m.partner i u).val (m.forward i hij u hr hb).2.2
          (m.partner i u).property.1).trans (rg.2 hb).symm)

end K1352.Forest
