import K914.Assembly

/-! Passing to an arbitrary index type. Each finite witness occurs in the
subproduct supported on finitely many indices. -/
set_option autoImplicit false
namespace K914
open scoped Pointwise
universe u v
variable {G : Type u} [Group G] {ι : Type v}

theorem finite_colors (F : ι → Subgroup G) (hfull : iSup F = ⊤)
    (s : Set G) (hs : s.Finite) :
    ∃ t : Set ι, t.Finite ∧ s ⊆ ↑(⨆ i : t, F i.val) := by
  classical
  have hw (x : G) : ∃ t : Set ι, t.Finite ∧ x ∈ ⨆ i : t, F i.val := by
    refine Subgroup.iSup_induction F
      (C := fun x => ∃ t : Set ι, t.Finite ∧ x ∈ ⨆ i : t, F i.val)
      (show x ∈ iSup F from hfull.symm ▸ Subgroup.mem_top x) ?_ ?_ ?_
    · intro i y hy
      exact ⟨{i},Set.finite_singleton _,le_iSup (fun k : ({i} : Set ι) => F k.val)
        ⟨i,Set.mem_singleton i⟩ hy⟩
    · exact ⟨∅,Set.finite_empty,Subgroup.one_mem _⟩
    · rintro a b ⟨t,ht,ha⟩ ⟨r,hr,hb⟩
      let K := ⨆ i : ↥(t ∪ r), F i.val
      have lt : (⨆ i : t, F i.val) ≤ K := iSup_le fun i =>
        le_iSup (fun k : ↥(t ∪ r) => F k.val) ⟨i.val,Or.inl i.property⟩
      have lr : (⨆ i : r, F i.val) ≤ K := iSup_le fun i =>
        le_iSup (fun k : ↥(t ∪ r) => F k.val) ⟨i.val,Or.inr i.property⟩
      exact ⟨t ∪ r,ht.union hr,K.mul_mem (lt ha) (lr hb)⟩
  choose t ht hx using hw
  let T := ⋃ x ∈ s, t x
  refine ⟨T,hs.biUnion fun x _ => ht x,fun x h => ?_⟩
  have hle : (⨆ i : t x, F i.val) ≤ ⨆ i : T, F i.val :=
    iSup_le fun i => le_iSup (fun k : T => F k.val)
      ⟨i.val,Set.mem_iUnion₂.mpr ⟨x,h,i.property⟩⟩
  exact hle (hx x)

theorem MixedProof.answer (m : MixedProof.{u}) (F : ι → Subgroup G)
    (hfull : iSup F = ⊤)
    (hab : ∀ i, ∀ a ∈ F i, ∀ b ∈ F i, a*b = b*a)
    (htor : ∀ i, ∀ a ∈ F i, IsOfFinOrder a)
    (hperm : ∀ i j, (F i : Set G) * (F j : Set G) = (F j : Set G) * (F i : Set G))
    (H : Subgroup G) (hfg : H.FG) : Finite H := by
  classical
  obtain ⟨s, he, hs⟩ := (Subgroup.fg_iff H).mp hfg
  obtain ⟨t,ht,hle⟩ := finite_colors F hfull s hs
  let := ht.fintype
  let e := (Fintype.equivFin t).symm
  let E : Fin (Fintype.card t) → Subgroup G := fun i => F (e i).val
  have hf : Family Set.univ E := by
    refine ⟨fun i a ha b hb => hab _ a ha b hb,fun i a ha => ⟨htor _ a ha,by simp⟩,?_⟩
    intro i j b hb a ha
    have hm : b*a ∈ (E j : Set G) * (E i : Set G) := ⟨b,hb,a,ha,rfl⟩
    rw [show (E j : Set G) * (E i : Set G) = (E i : Set G) * (E j : Set G)
      from hperm _ _] at hm
    obtain ⟨x,hx,y,hy,eq⟩ := hm
    exact ⟨x,hx,y,hy,eq.symm⟩
  have hsub : (⨆ i : t, F i.val) ≤ iSup E := by
    refine iSup_le fun i => ?_
    obtain ⟨j,rfl⟩ := e.surjective i
    exact le_iSup E j
  have hfin := (m.all hf s hs (fun x hx => hsub (hle hx))).1
  exact he ▸ hfin

end K914
