import K2180.Cover

/-! Programming finitely recognized sites, including countable internal copies. -/
namespace K2180.Local
open Set K2179.Recurrence K2179.LocalRules K2179.Selectors
open K2179.Localized (Site chart I₀ Induces Supported Placed Separated region chart_injective)
open K2179.Baseline (placed_rule)
open Recursion (Chart paste paste_off paste_on Hit)
noncomputable section

def label (r : ℕ) (p : Site) := word ternary r (doubled p)

structure Sites where
  T : Set Site
  nonempty : T.Nonempty
  radius : ℕ
  rule : WindowRule ternary radius T
  sep : Separated T I₀

variable {C : Sites} {β : Type*}

def Regular (u : C.T → β) : Prop :=
  ∃ r : ℕ, ∀ p q : C.T, label r p = label r q → u p = u q

theorem Regular.const (b : β) : Regular (C := C) (fun _ => b) := ⟨0,fun _ _ _ => rfl⟩

theorem Regular.map {γ : Type*} {u : C.T → β} (hu : Regular (C := C) u) (f : β → γ) :
    Regular (C := C) (fun p => f (u p)) := by
  obtain ⟨r,h⟩ := hu
  exact ⟨r,fun p q he => congrArg f (h p q he)⟩

theorem Regular.zip {γ δ : Type*} {u : C.T → β} {v : C.T → γ}
    (hu : Regular (C := C) u) (hv : Regular (C := C) v) (f : β → γ → δ) :
    Regular (C := C) (fun p => f (u p) (v p)) := by
  obtain ⟨r,h⟩ := hu
  obtain ⟨s,k⟩ := hv
  refine ⟨max r s,?_⟩
  intro p q e
  change f (u p) (v p) = f (u q) (v q)
  rw [h p q (word_shrink e (le_max_left _ _)), k p q (word_shrink e (le_max_right _ _))]

def Uses (C : Sites) (u : C.T → Line) (g : Line) : Prop :=
  (∀ p : C.T, Induces I₀ p (u p) g) ∧ Supported (region C.T I₀) g

theorem Uses.unique {u : C.T → Line} {g g' : Line} (a : Uses C u g) (b : Uses C u g') :
    g = g' := by
  ext x
  by_cases h : x ∈ region C.T I₀
  · obtain ⟨p,hp,t,ht,rfl⟩ := h
    rw [a.1 ⟨p,hp⟩ t ht,b.1 ⟨p,hp⟩ t ht]
  rw [a.2 _ h,b.2 _ h]

theorem generate {u : C.T → Line} (hu : Regular (C := C) u) (hs : ∀ p, Supported I₀ (u p)) :
    ∃ g, Uses C u g ∧ Law g := by
  classical
  obtain ⟨r,hr⟩ := hu
  letI := Fintype.ofFinite (Window r)
  have part (P : Finset (Window r)) :
      ∃ g : Line, Law g ∧ Supported (region C.T I₀) g ∧ ∀ p : C.T, ∀ x ∈ I₀,
        g (chart p x) = chart p (if label r p ∈ P then u p x else x) := by
    induction P using Finset.induction_on with
    | empty =>
      refine ⟨1,K2179.Baseline.Rule.one _,Supported.one _,?_⟩
      intro p x hx
      simp
    | @insert a P ha ih =>
      obtain ⟨g,hg,sg,eg⟩ := ih
      by_cases hex : ∃ p : C.T, label r p = a
      · obtain ⟨z,hz⟩ := hex
        let T := {p : Site | p ∈ C.T ∧ label r p = a}
        have sub : T ⊆ C.T := fun _ h => h.1
        have rule : WindowRule ternary (max C.radius r) T := by
          intro p q e
          have e₁ := C.rule p q (word_shrink e (le_max_left _ _))
          have e₂ : label r p = label r q := word_shrink e (le_max_right _ _)
          change (_ ∧ label r p = a) ↔ (_ ∧ label r q = a)
          rw [e₁,e₂]
        obtain ⟨f,hf⟩ := exists_placed (C.sep.mono sub) (hs z)
        refine ⟨g*f,hg.mul (placed_rule rule hf),sg.mul (fun x hx => hf.outside x ?_),?_⟩
        · rintro ⟨p,hp,t,ht,e⟩
          exact hx ⟨p,sub hp,t,ht,e⟩
        intro p x hx
        change g (f (chart p x)) = _
        by_cases h : label r p = a
        · have ht : (p:Site) ∈ T := ⟨p.property,h⟩
          rw [hf.inside p ht x hx,eg p _ ((hs z).maps hx),hr p z (h.trans hz.symm)]
          simp [h,ha]
        have hoff : chart p x ∉ region T I₀ := by
          rintro ⟨q,hq,y,hy,e⟩
          have he := C.sep q (sub hq) p p.property y hy x hx e
          exact h ((congrArg (label r) he.symm).trans hq.2)
        rw [hf.outside _ hoff,eg p x hx]
        simp [h]
      · refine ⟨g,hg,sg,?_⟩
        intro p x hx
        have hn : label r p ≠ a := fun h => hex ⟨p,h⟩
        rw [eg p x hx]
        simp [hn]
  obtain ⟨g,hg,sg,eg⟩ := part Finset.univ
  exact ⟨g,⟨fun p x hx => by simpa using eg p x hx,sg⟩,hg⟩

theorem Uses.law {u : C.T → Line} {g : Line} (h : Uses C u g)
    (hu : Regular (C := C) u) (hs : ∀ p, Supported I₀ (u p)) : Law g := by
  obtain ⟨g',h',hl⟩ := generate hu hs
  rwa [h.unique h']

def pose (p : Site) : Chart where
  fn := chart p
  sign := by
    cases h : p.2
    · right
      intro x y e
      simp [chart,h,e] <;> linarith
    · left
      intro x y e
      simp [chart,h,e] <;> linarith
  cont := by
    unfold chart
    cases h : p.2 <;> simp <;> fun_prop


theorem pose_map (L : Cover) (p : Site) : L.maps (pose p) (pose p) := by
  rcases p with ⟨i,_|_⟩
  · have h := L.flips (2*i)
    change L.maps (fun x => (i:ℝ) + -x) (fun x => (i:ℝ) + -x)
    simpa [chart,sub_eq_add_neg] using h
  · have h := L.shifts (2*i)
    change L.maps (fun x => (i:ℝ) + x) (fun x => (i:ℝ) + x)
    simpa [chart,add_comm] using h

variable {α : Type}

/-- All occurrences at a site lie within the same short collar. -/
structure Pattern (α : Type) where
  c : α → Chart
  sep : Recursion.Separated c
  inside : ∀ i x, c i x ∈ I₀

namespace Pattern
variable (a : Pattern α)

def boxes (C : Sites) (a : Pattern α) (k : C.T × α) := (pose k.1).comp (a.c k.2)

theorem apart (C : Sites) : Recursion.Separated (boxes C a) := by
  rintro ⟨p,i⟩ ⟨q,j⟩ x y e
  change chart p (a.c i x) = chart q (a.c j y) at e
  have h : p = q := Subtype.ext (C.sep _ p.property _ q.property _ (a.inside i x) _ (a.inside j y) e)
  subst q
  exact Prod.ext rfl (a.sep (chart_injective p e))

def distributed (C : Sites) (u : C.T → Line) := paste (a.apart C) (fun k => u k.1)
def within (v : Line) := paste a.sep (fun _ => v)

theorem within_support (v : Line) : Supported I₀ (a.within v) := by
  intro x hx
  apply paste_off
  rintro ⟨i,y,rfl⟩
  exact hx (a.inside i y)

theorem distribution (C : Sites) (u : C.T → Line) :
    Uses C (fun p => a.within (u p)) (a.distributed C u) := by
  constructor
  · intro p x hx
    by_cases h : Hit a.c x
    · obtain ⟨i,y,rfl⟩ := h
      exact (paste_on (a.apart C) (fun k => u k.1) (p,i) y).trans
        (congrArg (chart p) (paste_on a.sep (fun _ => u p) i y).symm)
    change _ = chart p (paste a.sep (fun _ => u p) x)
    rw [paste_off a.sep _ h]
    apply paste_off
    rintro ⟨⟨q,j⟩,y,e⟩
    change chart q (a.c j y) = chart p x at e
    have eq : q = p := Subtype.ext (C.sep _ q.property _ p.property _ (a.inside j y) _ hx e)
    subst q
    exact h ⟨j,y,chart_injective p e⟩
  · intro x hx
    apply paste_off
    rintro ⟨⟨q,j⟩,y,e⟩
    exact hx ⟨_,q.property,_,a.inside j y,e⟩

theorem local_update {u : C.T → Line} (h : Regular (C := C) u) : Law (a.distributed C u) :=
  (a.distribution C u).law (h.map a.within) (fun p => a.within_support (u p))

def ports (C : Sites) (a b : Pattern α) : Ports.Copies (C.T × α) C.T where
  input := boxes C a
  output := boxes C b
  place := Prod.fst
  ins := a.apart C
  outs := b.apart C

theorem change_law {u v : C.T → Line} {g : Line} (b : Pattern α) (h : Law g)
    (hu : Regular (C := C) u) (hv : Regular (C := C) v) :
    Law (Ports.modify (ports C a b) g u v) :=
  (b.local_update (C := C) (hv.zip hu (fun x y => x * y⁻¹))).mul h

end Pattern
#print axioms Pattern.change_law
end
end K2180.Local
