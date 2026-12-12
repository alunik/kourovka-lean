import K1352.Assign
import K1352.SumFacts
import K1352.Native
namespace K1352.Forest
noncomputable section
open Classical
variable {I X Y Z : Type} {T : I → Theory} {F : Forest T X} {j : I} {β : X → X}
    {B : Model (T j) Y} {b : Y} {f g : X → Y}

theorem fixed_same (hf : Pres (F.m j) B f) (hg : Pres (F.m j) B g)
    (h : F.Fixed j b f) (h' : F.Fixed j b g) {x : X} (hx : F.ground x) : f x = g x := by
  by_cases hr : F.root x = some j
  · apply F.det hr hf hg
    intro y hy
    have hm : F.ground y := F.kid_support hx hy
    exact (h _ hm (F.alien hr hy)).trans (h' _ hm (F.alien hr hy)).symm
  · exact (h _ hx hr).trans (h' _ hx hr).symm

theorem Fixed.pull (h : F.Fixed j b f) {l : X → X} (hl : Endo F.m l) :
    F.Fixed j b (f ∘ l) := by
  intro x hx hr
  have eq : l x = x := hx _ id hl (fun _ => Pres.ident _) (by simp)
  rw [Function.comp_apply, eq, h x hx hr]

theorem Matching.Rules.pull {m : F.Matching β j} {z : X} {l : X → X}
    (hl : Endo F.m l) (h : m.Rules b f (l z)) : m.Rules b (f ∘ l) z := by
  intro i hi u hu
  simp only [Function.comp_apply, F.sum_real_map hl]
  exact h i hi u hu

theorem Matching.Rules.push {m : F.Matching β j} {z : X} (h : m.Rules b f z) (l : Y → Z) :
    m.Rules (l b) (l ∘ f) z := by
  intro i hi u hu
  obtain ⟨h₁,h₂⟩ := h i hi u hu
  exact ⟨fun e => congrArg l (h₁ e), fun e => congrArg l (h₂ e)⟩

def gen (F : Forest T X) : F.Unary :=
  ⟨F.v 0, (F.var_support _ _).mpr rfl, fun h => (F.var_support _ _).mp h⟩
@[simp] theorem real_gen (F : Forest T X) (a : X) : F.real F.gen a = a := F.sub_v _ _

variable (m : F.Matching β j)

theorem Matching.single_agree {n : ℕ} (hf : Pres (F.m j) B f) (hg : Pres (F.m j) B g)
    (hf0 : F.Fixed j b f) (hg0 : F.Fixed j b g)
    (hf1 : m.Rules b f (F.v n)) (hg1 : m.Rules b g (F.v n))
    (he : f (F.v n) = g (F.v n)) {x : X} (hx : F.supported x {n}) : f x = g x := by
  let l := F.sub (fun _ => F.v n)
  let k := F.sub (fun _ => F.v 0)
  have hl : Endo F.m l := F.endo_sub _
  have hk : Endo F.m k := F.endo_sub _
  have hx' : F.supported (k x) {0} := by
    intro a c ha hc h
    apply hx (a ∘ k) (c ∘ k) (fun i => (ha i).comp (hk i)) (fun i => (hc i).comp (hk i))
    intro t _
    simpa only [Function.comp_apply, k, F.sub_v] using h 0 rfl
  have el : l (k x) = x := by
    apply hx (l ∘ k) id (fun i => (hl i).comp (hk i)) (fun _ => Pres.ident _)
    intro t ht
    simp [l, k, Set.mem_singleton_iff.mp ht]
  have e := m.agree (hf.comp (hl j)) (hg.comp (hl j)) (hf0.pull hl) (hg0.pull hl)
    (Matching.Rules.pull hl (by simpa [l] using hf1)) (Matching.Rules.pull hl (by simpa [l] using hg1))
    (by simpa [l] using he) hx'
  simpa only [Function.comp_apply, el] using e

theorem Matching.defaults (B : Model (T j) Y) (b : Y) (a : ℕ → Y) :
    ∃ d : X → Y, ∀ f, Pres (F.m j) B f →
      (∀ x, F.root x ≠ some j → (∃ n : ℕ, F.supported x {n}) → f x = d x) →
      F.Fixed j b f ∧ (∀ n, f (F.v n) = a n) ∧ ∀ n, m.Rules b f (F.v n) := by
  have one (n : ℕ) : ∃ l : X → Y, Pres (F.m j) B l ∧ F.Fixed j b l ∧
      m.Rules b l (F.v n) ∧ l (F.v n) = a n := by
    obtain ⟨p,hp,h0,h1,he⟩ := m.native B b (a n)
    have hl := F.endo_sub (fun _ => F.v 0)
    exact ⟨_, hp.comp (hl j), h0.pull hl, Matching.Rules.pull hl (by simpa using h1),
      by simpa using he⟩
  let l := fun n => (one n).choose
  have lp (n) : Pres (F.m j) B (l n) := (one n).choose_spec.1
  have l0 (n) : F.Fixed j b (l n) := (one n).choose_spec.2.1
  let d := fun x => if h : ∃ n : ℕ, F.supported x {n} then l h.choose x else b
  refine ⟨d, ?_⟩
  intro f hf h
  have he (n : ℕ) (x : X) (hx : F.supported x {n}) (hr : F.root x ≠ some j) :
      f x = l n x := by
    have hn : ∃ n : ℕ, F.supported x {n} := ⟨n,hx⟩
    rw [h x hr hn]
    unfold d
    rw [dite_eq_left hn]
    by_cases hi : hn.choose = n
    · rw [hi]
    · apply fixed_same (lp _) (lp n) (l0 _) (l0 _)
      refine F.sum_support_mono (F.sum_support_inter hn.choose_spec hx) ?_
      intro t ht
      exact (hi ((Set.mem_singleton_iff.mp ht.1).symm.trans (Set.mem_singleton_iff.mp ht.2))).elim
  have all (n : ℕ) (x : X) (hx : F.supported x {n}) : f x = l n x := by
    by_cases hr : F.root x = some j
    · exact F.det hr hf (lp n) fun y hy => he n y (F.kid_support hx hy) (F.alien hr hy)
    · exact he n x hx hr
  refine ⟨?_,?_,?_⟩
  · intro x hx hr
    exact (he 0 x (F.sum_support_mono hx (Set.empty_subset _)) hr).trans (l0 0 _ hx hr)
  · intro n
    exact (all n _ ((F.var_support n _).mpr rfl)).trans (one n).choose_spec.2.2.2
  · intro n i hi u hu
    have e (w : F.Unary) := all n _ (F.sum_real_supported w ((F.var_support n _).mpr rfl))
    rw [e u, e (m.partner i u)]
    exact (one n).choose_spec.2.2.1 i hi u hu

end
end K1352.Forest
