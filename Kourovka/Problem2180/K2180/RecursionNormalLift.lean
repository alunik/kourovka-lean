import K2180.RecursionNormal

/-! The normalized data of a child also lift term by term. -/
namespace K2180.Recursion.Child.Normal
open Local Arena Set
noncomputable section

variable {A : Base.Alphabet} {C U : Sites} {α δ : Type}
  {z z' : State A C α} {s : U.T ⊆ C.T} {L : Cover}

structure Above (B : Normal z s δ) (B' : Normal z' s δ) (L : Cover) : Prop where
  old : State.Above L z z'
  entry : L.maps B.D B'.D
  exit : L.maps B.F B'.F
  call : ∀ j, L.maps (B.e j) (B'.e j)
  free : L.maps B.ℓ B'.ℓ
  stored : ∀ p, L.maps (B.q p) (B'.q p)
  values : ∀ p, L.maps (B.r p) (B'.r p)

variable {B : Normal z s δ} {B' : Normal z' s δ}

theorem Above.path (e : Above B B' L) (w : List δ) : L.maps (B.path w) (B'.path w) :=
  Enlargement.slots (t := fun _ : Unit => B.ℓ) (t' := fun _ => B'.ℓ)
    e.call (fun _ => e.free) w ()

theorem Above.bind (e : Above B B' L) : Binding.Above B.binding B'.binding L where
  old := e.old
  input w := by have h := L.comp e.entry (e.path w); exact h
  output w := by have h := L.comp e.exit (e.path w); exact h
  values := e.values

theorem Above.child (e : Above B B' L) : State.Above L B.child B'.child :=
  e.bind.child

variable (B)

def reserve [Countable δ] : Register where
  charts := insert B.D (insert B.F (insert B.ℓ (range B.e)))
  lines := range B.q ∪ range B.r
  small := (((countable_range _).insert _).insert _).insert _
  few := (countable_range _).union (countable_range _)

theorem enlarge [Countable δ] (e : State.Above L z z')
    (hr : B.reserve.Lifted L) : ∃ B' : Normal z' s δ, Above B B' L := by
  obtain ⟨D,hD⟩ := hr.1 B.D (mem_insert _ _)
  obtain ⟨F,hF⟩ := hr.1 B.F (mem_insert_of_mem _ (mem_insert _ _))
  obtain ⟨ℓ,hℓ⟩ := hr.1 B.ℓ (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert _ _)))
  choose i hi using fun j => hr.1 (B.e j)
    (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert_of_mem _ ⟨j,rfl⟩)))
  choose q hq using fun p => hr.2 (B.q p) (Or.inl ⟨p,rfl⟩)
  choose r hr' using fun p => hr.2 (B.r p) (Or.inr ⟨p,rfl⟩)
  have reg : Regular (C := U) r := by
    obtain ⟨m,h⟩ := B.regular
    refine ⟨m,?_⟩
    intro p q eq
    have k := hr' p
    rw [h p q eq] at k
    exact DFunLike.ext _ _ (congrFun (L.unique k (hr' q)))
  have acts (p : U.T) (x : ℝ) :
      restrict s z'.value p (D x) = F (q p x) :=
    Enlargement.agree (L.comp (e.profile ⟨p,s p.property⟩) hD)
      (L.comp hF (hq p)) (B.acts p) x
  have ht : ∀ _ : Unit, L.maps B.ℓ ℓ := fun _ => hℓ
  have setup : Setup i (fun _ : Unit => ℓ) :=
    Enlargement.setup (t' := fun _ : Unit => ℓ) hi ht B.setup
  have sol (p : U.T) : Solution i (fun _ : Unit => ℓ) (single (r p)) (q p) :=
    Enlargement.solution (t' := fun _ : Unit => ℓ) (p' := single (r p))
      hi ht (fun _ => hr' p) (hq p) (B.sol p)
  exact ⟨⟨D,F,i,ℓ,setup,q,r,reg,acts,sol⟩,⟨e,hD,hF,hi,hℓ,hq,hr'⟩⟩

#print axioms enlarge
#print axioms Above.child
end
end K2180.Recursion.Child.Normal
