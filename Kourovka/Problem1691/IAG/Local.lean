import IAG.Limit
import IAG.Small
import IAG.ApConstruct

/-! The finite changes required at one successor stage. -/
set_option autoImplicit false
noncomputable section
namespace IAG
open FreeGroup
universe u
variable {X : Type u} {S A T : Set X} {a b : Aut X}

theorem LF.enclose (hl : LF a Set.univ) (hf : S.Finite) :
    ∃ T : Set X, T.Finite ∧ S ⊆ T ∧ Cl a T := by
  induction S, hf using Set.Finite.induction_on with
  | empty => exact ⟨∅,Set.finite_empty,Set.Subset.rfl,fun _ h => False.elim h⟩
  | @insert i S _ _ ih =>
    obtain ⟨K, hK, hS, hc⟩ := ih
    obtain ⟨B,hb,hi,_,hb'⟩ := hl i (Set.mem_univ _)
    exact ⟨B ∪ K,hb.union hK,Set.insert_subset (Or.inl hi)
      (hS.trans Set.subset_union_right), hb'.union hc⟩

theorem LF.freeze (hl : LF a A) (hf : (S \ A).Finite) (hw : LF a Set.univ) :
    ∃ T : Set X, S ⊆ T ∧ (T \ A).Finite ∧ cover a S T := by
  obtain ⟨K,hK,hs,hc⟩ := hw.enclose hf
  refine ⟨A ∪ K,fun i hi => ?_, hK.subset ?_, ?_⟩
  · by_cases ha : i ∈ A
    · exact Or.inl ha
    · exact Or.inr (hs ⟨hi,ha⟩)
  · exact fun _ h => h.1.resolve_left h.2
  · intro i hi
    by_cases ha : i ∈ A
    · obtain ⟨B,hb,hbi,hba,hbc⟩ := hl i ha
      exact ⟨B,hb,hbi,hba.trans Set.subset_union_left,hbc⟩
    · exact ⟨K,hK,hs ⟨hi,ha⟩,Set.subset_union_right,hc⟩

theorem fixed_cl (h : ∀ i ∈ S, a (of i) = of i) : Cl a S := by
  intro i hi
  rw [h i hi, show a⁻¹ (of i) = of i by apply a.injective; rw [MulAut.apply_inv_self,h i hi]]
  exact ⟨gen hi,gen hi⟩

theorem LF.ag (hl : LF a S) (he : Ag b a S) : LF b S := cover.ag hl he

theorem LF.support (ha : LF a A) (hs : Supp a A) : LF a Set.univ := by
  intro i _
  by_cases h : i ∈ A
  · obtain ⟨K,hf,hk,_,hc⟩ := ha i h
    exact ⟨K,hf,hk,Set.subset_univ _,hc⟩
  · exact ⟨{i},Set.finite_singleton _,Set.mem_singleton _,Set.subset_univ _,
      fixed_cl (by intro j hj; rw [Set.mem_singleton_iff.mp hj]; exact hs.2 i h)⟩

def Completion (X : Type u) : Prop :=
  ∀ (u0 : Aut X) (D Y : Set X), Y.Finite → D ⊆ Y →
      (∀ x ∈ D, u0 (of x) ∈ span Y) → ∃ v : Aut X, Supp v Y ∧ Ag v u0 D

variable [Infinite X]

theorem localise (comp : Completion X) (hia : IA a) (hl : LF a A)
    (hs : Small A) (hf : (S \ A).Finite) :
    ∃ v : Aut X, IA v ∧ Ag v a (A ∪ S) ∧ LF v Set.univ ∧
      ∃ Y : Set X, Y.Finite ∧ Supp v (A ∪ Y) := by
  obtain ⟨b, hb,he,hib⟩ := restrictAut hl.cl
  have hi := hib hia
  have fixA : ∀ i ∈ A, (b⁻¹ * a) (of i) = of i := by
    intro i h
    rw [MulAut.mul_apply, ← he i h, MulAut.inv_apply_self]
  obtain ⟨c,hic,⟨Y,hy,hc⟩,hec,hfix⟩ :=
    approx_of_complete comp _ (hi.inv.mul hia) A _ hs hf fixA
  have eg : Ag (b * c) a (A ∪ S) := by
    intro i h
    rw [MulAut.mul_apply]
    by_cases hm : i ∈ A
    · rw [hfix i hm,he i hm]
    · rw [hec i ⟨h.resolve_left hm, hm⟩,MulAut.mul_apply,MulAut.apply_inv_self]
  refine ⟨b * c,hi.mul hic,eg,?_,Y,hy,
    (hb.mono Set.subset_union_left).mul (hc.mono Set.subset_union_right)⟩
  have hbl := (hl.ag he).support hb
  obtain ⟨K,hK,hYK,hcb⟩ := hbl.enclose hy
  intro i _
  obtain ⟨L,hlf,hli,_,hlc⟩ := hbl i (Set.mem_univ _)
  exact ⟨L ∪ K,hlf.union hK,Or.inl hli,Set.subset_univ _,
    (hlc.union hcb).mul (hc.mono (hYK.trans Set.subset_union_right)).1⟩

theorem install (comp : Completion X) (hia : IA a) (hl : LF a A)
    (hAS : A ⊆ S) (hs : Small S) (hf : (S \ A).Finite) (p : Pattern X) :
    ∃ (v : Aut X) (r : Equiv.Perm X), IA v ∧ Ag v a S ∧
      Disjoint (r '' p.L) S ∧ Real v p r := by
  have hsa : Small A := lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hAS) hs
  obtain ⟨b,hb,heg,_,Y,hy,hby⟩ := localise comp hia hl hsa hf
  obtain ⟨r,hp,hd⟩ := fresh p.P p.L (S ∪ Y) p.fp p.fl p.dis (hs.union (small_fin hy))
  let u := ren r * p.a * (ren r)⁻¹
  have uf (j : X) (hj : j ∉ r '' p.L) : u (of j) = of j := by
    have hn : r.symm j ∉ p.L := fun h => hj ⟨_, h, r.apply_symm_apply _⟩
    have e : p.a (of (r.symm j)) = of (r.symm j) := by
      by_cases h : r.symm j ∈ p.P
      · exact p.fixP _ h
      · exact p.su.2 _ (fun e => hn (e.resolve_left h))
    simp only [u,MulAut.mul_apply,ren_inv_of,e,ren_of,Equiv.apply_symm_apply]
  refine ⟨u * b,r,(p.ia.conj _).mul hb,?_,hd.mono_right Set.subset_union_left,hp,?_⟩
  · intro j hj
    have hag : Ag u 1 (S ∪ Y) :=
      fun k hk => uf k (fun h => Set.disjoint_left.mp hd h hk)
    have hc := hby.mono (Set.union_subset_union hAS (Set.Subset.refl Y))
    exact (hag.word (hc.1 j (Or.inl hj)).1).trans (heg j (Or.inr hj))
  · intro j hj
    have hnot : r j ∉ A ∪ Y := fun h => Set.disjoint_left.mp hd ⟨j,hj,rfl⟩
      (Set.union_subset_union hAS (Set.Subset.refl Y) h)
    rw [MulAut.mul_apply,hby.2 _ hnot]
    simp only [u,MulAut.mul_apply,ren_inv_of,Equiv.symm_apply_apply]
end IAG
