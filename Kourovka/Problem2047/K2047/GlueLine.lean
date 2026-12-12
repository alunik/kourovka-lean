import K2047.GluePatch

/-! The two local shift prescriptions on the space of labelled lines. -/
noncomputable section
open Set

namespace K2047.Glue

def edge (a : A) (s : Bool) (i : ℤ) : Set X :=
  Sum.inl '' {x : Line | usable x i a s}

def dom (a : A) : Set X := edge a true 0 ∪ edge a false (-1)
def ran (a : A) : Set X := edge a true (-1) ∪ edge a false 0

private def shift (k : ℤ) : X → X
  | .inl x => .inl (fun i => x (i+k))
  | .inr x => .inr x

private theorem contShift (k : ℤ) : Continuous (shift k) := by
  apply continuous_sum_dom.mpr
  constructor
  · change Continuous ((Sum.inl ∘ fun x : Line => fun i : ℤ => x (i+k)) : Line → X)
    exact continuous_inl.comp (continuous_pi fun i => continuous_apply (i+k))
  · exact continuous_inr

private theorem clEdge (a : A) (s : Bool) (i : ℤ) : IsClopen (edge a s i) := by
  have he (j : ℤ) (v : Symbol) : IsClopen {x : Line | x j = v} :=
    (isClopen_discrete ({v} : Set Symbol)).preimage (continuous_apply j)
  have hc : IsClopen {x : Line | usable x i a s} :=
    (he i (.inl (a,s))).inter
      ((he (i-1) (.inl (a,!s))).compl.inter (he (i+1) (.inl (a,!s))).compl)
  exact ⟨isClosedMap_inl _ hc.isClosed, isOpenMap_inl _ hc.isOpen⟩

private theorem edgeShift (a : A) (s : Bool) (i j k : ℤ) (e : j+k = i) :
    MapsTo (shift k) (edge a s i) (edge a s j) := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨fun n => x (n+k), ?_, rfl⟩
  change usable x i a s at hx
  change usable (fun n => x (n+k)) j a s
  simpa only [usable, e, show j-1+k=i-1 by omega, show j+1+k=i+1 by omega] using hx

private theorem undo (x : Line) (k l : ℤ) (h : k+l=0) :
    shift l (shift k (.inl x)) = .inl x := by
  change Sum.inl (fun i => x (i+l+k)) = (Sum.inl x : X)
  exact congrArg Sum.inl (funext fun i => congrArg x (by omega))

private theorem shiftPatch (a : A) (s : Bool) (i j k : ℤ) (e : j+k = i) :
    Patch (edge a s i) (edge a s j) (shift k) := by
  have inv : InvOn (shift (-k)) (shift k) (edge a s i) (edge a s j) := by
    constructor
    · rintro _ ⟨x,_,rfl⟩
      exact undo x k (-k) (by omega)
    · rintro _ ⟨x,_,rfl⟩
      exact undo x (-k) k (by omega)
  exact ⟨clEdge .., clEdge .., (contShift k).continuousOn,
    inv.bijOn (edgeShift a s i j k e) (edgeShift a s j i (-k) (by omega))⟩

private theorem noOverlap (a : A) (s : Bool) :
    Disjoint (edge a s 0) (edge a (!s) (-1)) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  have e' : y = x := Sum.inl.inj e
  subst y
  exact hx.2.1 hy.1

theorem dom_sub (a : A) : dom a ⊆ L := by
  rintro _ (⟨x,_,rfl⟩ | ⟨x,_,rfl⟩) <;> exact ⟨x,rfl⟩

theorem ran_sub (a : A) : ran a ⊆ L := by
  rintro _ (⟨x,_,rfl⟩ | ⟨x,_,rfl⟩) <;> exact ⟨x,rfl⟩

theorem dom_gap (a : A) : (L \ dom a).Nonempty := by
  refine ⟨.inl (fun _ => .inr false), ⟨_,rfl⟩, ?_⟩
  simp [dom,edge,usable]

theorem ran_gap (a : A) : (L \ ran a).Nonempty := by
  refine ⟨.inl (fun _ => .inr false), ⟨_,rfl⟩, ?_⟩
  simp [ran,edge,usable]

def Prescribed (a : A) (f : X → X) : Prop :=
  (∀ x : Line, usable x 0 a true → f (.inl x) = .inl (fun i => x (i+1))) ∧
  (∀ x : Line, usable x (-1) a false → f (.inl x) = .inl (fun i => x (i-1)))

theorem Prescribed.extend {a : A} {f g : X → X}
    (p : Prescribed a f) (h : EqOn g f (dom a)) : Prescribed a g := by
  constructor
  · intro x hx
    exact (h (Or.inl ⟨x,hx,rfl⟩)).trans (p.1 x hx)
  · intro x hx
    exact (h (Or.inr ⟨x,hx,rfl⟩)).trans (p.2 x hx)

theorem linePatch (a : A) : ∃ f, Patch (dom a) (ran a) f ∧ Prescribed a f := by
  have p := shiftPatch a true 0 (-1) 1 (by decide)
  have q := shiftPatch a false (-1) 0 (-1) (by decide)
  obtain ⟨f, pf, hf, hg⟩ := p.join q (noOverlap a true) (noOverlap a false).symm
  refine ⟨f,pf,?_,?_⟩
  · intro x hx
    exact hf ⟨x,hx,rfl⟩
  · intro x hx
    simpa only [shift,sub_eq_add_neg] using hg (show Sum.inl x ∈ edge a false (-1)
      from ⟨x,hx,rfl⟩)

/-- The two labels incident to the origin cannot prescribe all three transfers. -/
theorem transferCover (x : X) (hx : x ∈ L) :
    ∃ i : Fin 3, x ∈ L \ dom (.inr i) := by
  obtain ⟨y,rfl⟩ := hx
  by_contra! h
  have incident (i : Fin 3) : y 0 = .inl (.inr i, true) ∨
      y (-1) = .inl (.inr i, false) := by
    have d : Sum.inl y ∈ dom (.inr i) := by
      by_contra hd
      exact h i ⟨⟨y,rfl⟩,hd⟩
    simp only [dom, edge, mem_union, mem_image, mem_ofPred_eq, Sum.inl.injEq,
      exists_eq_right] at d
    exact d.imp And.left And.left
  rcases incident 0 with h₀ | h₀ <;> rcases incident 1 with h₁ | h₁ <;>
    rcases incident 2 with h₂ | h₂ <;> simp_all

end K2047.Glue
