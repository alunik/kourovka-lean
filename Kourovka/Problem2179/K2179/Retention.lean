import K2179.Coarsen
import K2179.Deployment

/-! The substitution of a stored letter and a fixed controller, determined
locally by each parent, produces another actual stage of the construction. -/
namespace K2179.Stages
open K2179.Spacing K2179.Spacing.Selection K2179.Letters K2179.Units K2179.Recurrence
noncomputable section
variable {A : Alphabet} {G : Grid} {g : K2179.Word A.d}

theorem retention (p : A.Prepared G g) (L : Selection p.P (p.D : ℝ)) :
    Retains (p := p) L := by
  intro f z h live
  let a : L.Index → Letter := fun i => if i.2 then frozen (z i.1) else f i.1
  let B := Change.mk L.parentOf (L.writeLetters (freezes p.q p.finite) a)
  have loc : L.ByParent a := by
    obtain ⟨n,hn⟩ := h
    refine ⟨n,?_⟩
    intro j j' e b
    obtain ⟨ef,ez⟩ := hn j j' e
    simp only [a,ef,ez]
  have hq : ByWindow (freezes p.q p.finite) := by
    obtain ⟨k,hk⟩ := p.regular
    exact ⟨k,fun m m' e => freezes_eq p.finite (hk m m' e)⟩
  have ok : B.Compatible G L.Q L.s :=
    L.writeLetters_compatible p.tiling hq loc live
  refine ⟨_,⟨B.next G,B.good ok,rfl⟩,B.subset A p.tiling,?_⟩
  rintro _ ⟨q,rfl⟩
  refine ⟨q,?_⟩
  rw [B.tuple_eq A p.tiling]
  apply congrArg (A.tuple G)
  funext m
  by_cases h : ∃ i, L.centre i = m
  · obtain ⟨i,rfl⟩ := h
    have match_i : B.matching (L.centre i) = true := by
      apply decide_eq_true
      change ternary (L.centre i) = ternary (L.parentOf (L.centre i))
      rw [L.parentOf_centre,L.aligned]
    rw [Change.old,ite_eq_left match_i,L.write_on]
    simp only [B,L.writeLetters_on,L.parentOf_centre]
    rcases i with ⟨j,_|_⟩ <;> rfl
  · rw [Change.old,L.write_off _ _ _ h]
    simp only [B,L.writeLetters_off _ _ _ h]
    rfl

#print axioms retention
end
end K2179.Stages
