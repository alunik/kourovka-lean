import K2179.Station

/-! Assemble a layout for any finite catalogue of readers, using actual
stage substitutions and a separate spatial identity in two layers.
Every parent can retain an independent value of the new free parameter. -/
namespace K2179.Stages
open K2179.Units K2179.Letters K2179.Readout K2179.Spacing K2179.Recurrence K2179.Selectors
noncomputable section

variable {A : Alphabet} {G : Grid} {g : K2179.Word A.d}
  {p : A.Prepared G g} {L : Selection p.P (p.D : ℝ)}
  {β τ : Type} [Finite τ]

def assignment (L : Selection p.P (p.D : ℝ)) (u : L.ParentId → Parameter)
    (z : L.ParentId → Supply) (i : L.Index) : Parameter :=
  if i.2 then (z i.1).val else u i.1

def Retains (L : Selection p.P (p.D : ℝ)) : Prop :=
  ∀ (f : L.ParentId → Letter) (z : L.ParentId → Supply),
    (∃ n, ∀ j j', word ternary n (L.occ j) = word ternary n (L.occ j') →
      f j = f j' ∧ z j = z j') →
    (∀ j, ∃ u v, ∀ q x, (f j).F q false (Sep.front u x) = Sep.front v (q false x)) →
    ∃ V ∈ A.stages, V ⊆ A.stage G ∧ ∀ s ∈ V, ∃ q : Values,
      s = A.tuple G (L.write p.q (assignment (p := p) L
         (fun j => applyLetter (f j) (q j.val)) z))

structure Deployment (p : A.Prepared G g) (L : Selection p.P (p.D : ℝ)) (β τ : Type) where
  color : L.ParentId → β
  local_color : ∃ n, ∀ j j', word ternary n (L.occ j) = word ternary n (L.occ j') →
    color j = color j'
  T : β → Station τ A.d
  atParent : ∀ b, (T b).I → L.ParentId
  same : ∀ b x, color (atParent b x) = b
  layers : List (β × τ)
  storage : ∀ (b : β) (r : Values) (x : (T b).I) y,
    G.extra r ((T b).input (x,y)) = (T b).output (x,(r (L.centre (atParent b x,false))).val false y)
  controller : ∀ b i j (r : Values),
    (∀ x, r (L.centre (atParent b x,true)) = ((T b).controller i j).val) →
    (T b).Ready (A.tuple G r) (A.index none) i j

namespace Deployment
variable (E : Deployment p L β τ)

def script (l : β × τ) : Script A.d := (E.T l.1).script l.2

def Factors (N : ℕ) (F : β → Targets τ Supply) : Prop :=
  ∀ (u : L.ParentId → Parameter) (z : β → Supply),
    ∃ y : β × τ → Line,
      K2179.eval (A.tuple G (L.write p.q (assignment (p := p) L u (z ∘ E.color)))) g ^ N =
        (E.layers.map y).prod ∧
      ∀ l : β × τ, (E.T l.1).Acts (F l.1) l.2 (z l.1) (u ∘ E.atParent l.1) (y l)

abbrev blocks (F : β → Targets τ Supply) (b : β) := (E.T b).block (F b)

theorem layout (keep : Retains (p := p) L) {N : ℕ} {F : β → Targets τ Supply}
    (fac : E.Factors N F) :
    Nonempty (Layout (A.index none) A.stages (A.stage G) g N (E.layers.map E.script)) := by
  refine ⟨⟨β,E.blocks F,β × τ,E.layers,Prod.fst,fun l => l.2,E.script,rfl,?_⟩⟩
  intro c
  let f (b : β) := (c b).Q
  let z (b : β) := (E.T b).controller (c b).i (c b).j
  obtain ⟨n,hn⟩ := E.local_color
  obtain ⟨V,hV,sub,act⟩ := keep (f ∘ E.color) (z ∘ E.color)
    ⟨n,fun j j' e => ⟨congrArg f (hn j j' e),congrArg z (hn j j' e)⟩⟩
    (fun j => ⟨_,_,(c (E.color j)).free⟩)
  refine ⟨V,hV,sub,?_⟩
  intro s hs
  obtain ⟨q,rfl⟩ := act s hs
  let u (j : L.ParentId) := applyLetter (f (E.color j)) (q j.val)
  let r := L.write p.q (assignment (p := p) L u (z ∘ E.color))
  obtain ⟨y,eq,hy⟩ := fac u z
  refine ⟨y,eq,?_⟩
  rintro ⟨b,t⟩
  apply (E.T b).mount (F b) (c b) t (q := fun x => q (E.atParent b x).val)
  · apply E.controller
    intro x
    simp only [L.write_on,assignment,ite_true, Function.comp_apply,E.same]
    rfl
  · intro x a
    change A.tuple G r (A.index none) _ = _
    rw [A.extra,E.storage]
    simp only [r,L.write_on,assignment, Bool.false_eq_true, ite_false,u,E.same]
    rfl
  · have he : u ∘ E.atParent b = fun x => applyLetter (c b).Q (q (E.atParent b x).val) := by
      funext x
      simp only [Function.comp_apply,u,E.same]
      rfl
    have h : (E.T b).Acts (F b) t (z b) (u ∘ E.atParent b) (y (b,t)) := hy (b,t)
    rw [he] at h
    exact h

theorem step (keep : Retains (p := p) L)
    (h : ∀ N, 0 < N → ∃ F, E.Factors N F) :
    ∃ ps, ∀ N, 0 < N → Nonempty (Layout (A.index none) A.stages (A.stage G) g N ps) := by
  refine ⟨E.layers.map E.script,?_⟩
  intro N hN
  obtain ⟨F,hF⟩ := h N hN
  exact E.layout keep hF

end Deployment
#print axioms Deployment.layout
#print axioms Deployment.step
end
end K2179.Stages
