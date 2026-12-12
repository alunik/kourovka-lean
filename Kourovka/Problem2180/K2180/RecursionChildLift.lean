import K2180.RecursionChild

/-! Promotion of the same visible occurrences through an arbitrary cover. -/
namespace K2180.Recursion.Child.Binding
open Local Arena Set
noncomputable section
variable {A : Base.Alphabet} {C U : Sites} {α δ : Type}
    {z z' : State A C α} {s : U.T ⊆ C.T} {L : Cover}

structure Above (B : Binding z s δ) (B' : Binding z' s δ) (L : Cover) : Prop where
  old : State.Above L z z'
  input : ∀ j, L.maps (B.input j) (B'.input j)
  output : ∀ j, L.maps (B.output j) (B'.output j)
  values : ∀ p, L.maps (B.value p) (B'.value p)

theorem Above.child {B : Binding z s δ} {B' : Binding z' s δ}
    (e : Above B B' L) : State.Above L B.child B'.child where
  marks := e.old.marks
  denom := e.old.denom
  input k := by
    have h := L.comp (e.old.input k.1) (e.input k.2)
    exact h
  output k := by
    have h := L.comp (e.old.output k.1) (e.output k.2)
    exact h
  macro_map := e.old.macro_map
  profile := e.values

variable (B : Binding z s δ)

def reserve [Countable δ] : Register where
  charts := range B.input ∪ range B.output
  lines := range B.value
  small := (countable_range _).union (countable_range _)
  few := countable_range _

theorem enlarge [Countable δ] (e : State.Above L z z')
    (hr : B.reserve.Lifted L) : ∃ B' : Binding z' s δ, Above B B' L := by
  choose i hi using fun j => hr.1 (B.input j) (Or.inl ⟨j,rfl⟩)
  choose o ho using fun j => hr.1 (B.output j) (Or.inr ⟨j,rfl⟩)
  choose v hv using fun p => hr.2 (B.value p) ⟨p,rfl⟩
  have reg : Regular (C := U) v := by
    obtain ⟨r,h⟩ := B.regular
    refine ⟨r,?_⟩
    intro p q eq
    have k := hv p
    rw [h p q eq] at k
    exact DFunLike.ext _ _ (congrFun (L.unique k (hv q)))
  have acts (p : U.T) (j : δ) (x : ℝ) :
      restrict s z'.value p (i j x) = o j (v p x) :=
    Enlargement.agree (L.comp (e.profile ⟨p,s p.property⟩) (hi j))
      (L.comp (ho j) (hv p)) (B.acts p j) x
  exact ⟨⟨i,o,Enlargement.sep hi B.ins,Enlargement.sep ho B.outs,v,reg,acts⟩,
    ⟨e,hi,ho,hv⟩⟩

#print axioms enlarge
#print axioms change_child
end
end K2180.Recursion.Child.Binding
