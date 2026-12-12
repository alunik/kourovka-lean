import K2180.RecursionAccess

/-!
# Compactly interior shift supports under later enlargements

All shifts used on the input side of an access word are supported
strictly inside the corresponding input sites. This is the only place
where arbitrary behavior of the word outside those sites matters.
-/
namespace K2180.Recursion.Access
open Set
noncomputable section

variable {ι : Type*} {I I' O O' Y Y' : ι → Chart}
variable {U U' V V' C C' W W' : Line} {S S' q q' : ι → Line} {L : Enlargement}

structure Held (I : ι → Chart) (S : ι → Line) (U : Line) : Prop where
  acts : Reads U I I S
  support : ∃ F : Set ℝ, IsClosed F ∧ (∀ x ∈ F, Hit I x) ∧ ∀ x ∉ F, U x = x

theorem Held.eq (h : Held I S U) (hi : Separated I) : U = paste hi S := by
  ext x
  by_cases hx : Hit I x
  · obtain ⟨i,y,rfl⟩ := hx
    rw [h.acts i,paste_on]
  obtain ⟨F,_,inside,off⟩ := h.support
  rw [off x (mt (inside x) hx),paste_off hi _ hx]

theorem guarded (hi : Separated I) (hl : LocallyFinite (fun i => range (I i)))
    (hS : ∀ i x, x ∉ Ioo (0:ℝ) 1 → S i x = x) : Held I S (paste hi S) where
  acts i x := paste_on hi S i x
  support := by
    let D := fun i => (I i) '' Icc (0:ℝ) 1
    have lf : LocallyFinite D := hl.subset fun i => image_subset_range _ _
    refine ⟨⋃ i, D i,lf.isClosed_iUnion (fun i => (isCompact_Icc.image (I i).cont).isClosed),
      ?_,?_⟩
    · intro x hx
      obtain ⟨i,y,_,rfl⟩ := mem_iUnion.mp hx
      exact ⟨i,y,rfl⟩
    · intro x hx
      by_cases ht : Hit I x
      · obtain ⟨i,y,rfl⟩ := ht
        have hy : y ∉ Ioo (0:ℝ) 1 :=
          fun e => hx (mem_iUnion.mpr ⟨i,y,Ioo_subset_Icc_self e,rfl⟩)
        rw [paste_on,hS i y hy]
      exact paste_off hi S ht

theorem Reads.lift (h : Reads W I O q) (hw : L.maps W W')
    (hi : ∀ i, L.maps (I i) (I' i)) (ho : ∀ i, L.maps (O i) (O' i))
    (hq : ∀ i, L.maps (q i) (q' i)) : Reads W' I' O' q' :=
  fun i => Enlargement.agree (L.comp hw (hi i)) (L.comp (ho i) (hq i)) (h i)

theorem Held.lift (h : Held I S U) (hu : L.maps U U')
    (hi : ∀ i, L.maps (I i) (I' i)) (hs : ∀ i, L.maps (S i) (S' i))
    (hg : ∀ F, IsOpen F → EqOn U id F → EqOn U' id (L.π ⁻¹' F)) :
    Held I' S' U' where
  acts := h.acts.lift hu hi hi hs
  support := by
    obtain ⟨F,hF,inside,off⟩ := h.support
    exact ⟨L.π ⁻¹' F,hF.preimage (L.mono.continuous_of_surjective L.onto),
      fun x hx => (Enlargement.hit hi x).mpr (inside _ hx),
      fun x hx => hg _ hF.isOpen_compl (fun y hy => off y hy) hx⟩

variable {α β : ι → Type*} {A A' : ∀ i, Record (α i) (β i)}

structure Controller (I O Y : ι → Chart) (A : ∀ i, Record (α i) (β i))
    (W U C : Line) : Prop where
  ins : Separated I
  outs : Separated O
  targets : Separated Y
  good : ∀ i, (A i).Good
  reads : Reads W I O (fun i => (A i).q)
  shift : Held I (fun i => (A i).f.S) U
  strips : ∀ i x, C (Y i x) = O i ((A i).f.b x)

theorem Controller.lift (h : Controller I O Y A W U C)
    (hi : ∀ i, L.maps (I i) (I' i)) (ho : ∀ i, L.maps (O i) (O' i))
    (hy : ∀ i, L.maps (Y i) (Y' i)) (ha : ∀ i, Record.Lift (A i) (A' i) L)
    (hw : L.maps W W') (hu : L.maps U U') (hc : L.maps C C')
    (hg : ∀ F, IsOpen F → EqOn U id F → EqOn U' id (L.π ⁻¹' F)) :
    Controller I' O' Y' A' W' U' C' where
  ins := Enlargement.sep hi h.ins
  outs := Enlargement.sep ho h.outs
  targets := Enlargement.sep hy h.targets
  good i := (h.good i).enlarge (ha i)
  reads := h.reads.lift hw hi ho (fun i => (ha i).param)
  shift := h.shift.lift hu hi (fun i => (ha i).shift) hg
  strips i := Enlargement.agree (L.comp hc (hy i)) (L.comp (ho i) (ha i).band) (h.strips i)

theorem Controller.revise (h : Controller I O Y A W U C)
    (p' : ∀ i, β i → Line) (hw : Reads W' I O (fun i => ((A i).assign (p' i)).q))
    (V : Line) :
    Controller I O Y (fun i => (A i).assign (p' i)) W' U C ∧
    read W' U V C * (read W U V C)⁻¹ =
      paste h.targets (fun i => ((A i).assign (p' i)).M * (A i).M⁻¹) := by
  refine ⟨⟨h.ins,h.outs,h.targets,fun i => (h.good i).terminal_change (p' i),
    hw,h.shift,h.strips⟩,?_⟩
  conv_lhs => rw [h.shift.eq h.ins]
  exact update h.ins h.outs h.targets h.good p' h.reads hw h.strips V

#print axioms guarded
#print axioms Controller.lift
#print axioms Controller.revise

end
end K2180.Recursion.Access
