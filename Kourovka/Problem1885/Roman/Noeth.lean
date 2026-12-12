import Roman.Defs

namespace Roman
open Subgroup
variable {G Q : Type*} [Group G] [Group Q]

lemma fg_map {S : Subgroup G} (f : G →* Q) (hs : S.FG) : (S.map f).FG := by
  obtain ⟨s,rfl,h⟩ := S.fg_iff.mp hs
  exact (Subgroup.fg_iff _).mpr ⟨_, (f.map_closure _).symm, h.image _⟩

lemma fg_lift {S : Subgroup G} (f : G →* Q) (hi : (S.map f).FG) :
    ∃ s : Set G, s ⊆ S ∧ s.Finite ∧ (closure s).map f = S.map f := by
  obtain ⟨t,ht,ft⟩ := (S.map f).fg_iff.mp hi
  have h : t ⊆ f '' (S : Set G) := (closure_le (S.map f)).mp ht.le
  obtain ⟨s,hs,fs,e⟩ := ft.exists_subset_finite_image_eq h
  exact ⟨s, hs, fs, by rw [MonoidHom.map_closure,e,ht]⟩

lemma fg_extension {S : Subgroup G} (f : G →* Q) (hi : (S.map f).FG)
    (hk : (S ⊓ f.ker).FG) : S.FG := by
  obtain ⟨s,hs,fs,eq⟩ := fg_lift f hi
  let T := closure s
  have ht : T ≤ S := (closure_le S).mpr hs
  have e : S = T ⊔ (S ⊓ f.ker) := by
    apply le_antisymm _ (sup_le ht inf_le_left)
    intro x hx
    obtain ⟨y,hy,ey⟩ := (show f x ∈ T.map f by rw [show T.map f = S.map f from eq]; exact ⟨_,hx,rfl⟩)
    have hz : y⁻¹*x ∈ S ⊓ f.ker := ⟨S.mul_mem (S.inv_mem (ht hy)) hx, by
      change f (y⁻¹*x) = 1; rw [map_mul, map_inv, ey, inv_mul_cancel]⟩
    exact mul_inv_cancel_left y x ▸ (T ⊔ (S ⊓ f.ker)).mul_mem
      ((show T ≤ T ⊔ (S ⊓ f.ker) from le_sup_left) hy)
      ((show S ⊓ f.ker ≤ T ⊔ (S ⊓ f.ker) from le_sup_right) hz)
  rw [e]
  exact ((Subgroup.fg_iff T).mpr ⟨_,rfl,fs⟩).sup hk

lemma Noeth.map {S : Subgroup G} (hs : Noeth S) (f : G →* Q) : Noeth (S.map f) := by
  intro V hv
  have e : (V.comap f ⊓ S).map f = V := by
    apply le_antisymm (map_le_iff_le_comap.mpr inf_le_left)
    intro x hx
    obtain ⟨y,hy,rfl⟩ := hv hx
    exact ⟨_,⟨hx,hy⟩,rfl⟩
  rw [← e]
  exact fg_map _ (hs _ inf_le_right)

lemma noeth_extension {S : Subgroup G} (f : G →* Q) (hi : Noeth (S.map f))
    (hk : Noeth f.ker) : Noeth S := by
  intro V hv
  exact fg_extension f (hi _ (map_mono hv)) (hk _ inf_le_right)

lemma Noeth.sup {S T : Subgroup G} [T.Normal] (hs : Noeth S) (ht : Noeth T) :
    Noeth (S ⊔ T) := by
  let f := QuotientGroup.mk' T
  have e : (S ⊔ T).map f = S.map f := by
    apply le_antisymm _ (map_mono le_sup_left)
    apply map_le_iff_le_comap.mpr
    rw [comap_map_eq, QuotientGroup.ker_mk']
  exact noeth_extension f (by rw [e]; exact hs.map f) (by rw [QuotientGroup.ker_mk']; exact ht)

lemma noeth_abelian (A : Subgroup G) (ha : A.FG) (hc : IsMulCommutative A) : Noeth A := by
  let _ : CommGroup A := { (inferInstance : Group A) with mul_comm := fun x y => Subtype.ext ((le_centralizer_iff_isMulCommutative.mpr hc y.2) x x.2) }
  have : Module.Finite ℤ (Additive A) := Module.Finite.iff_addGroup_fg.mpr
    (GroupFG.iff_add_fg.mp ((Group.fg_iff_subgroup_fg A).mpr ha))
  intro S hs
  have h : (S.subgroupOf A).FG := by
    rw [Subgroup.fg_iff_add_fg, ← (S.subgroupOf A).toAddSubgroup.toIntSubmodule_toAddSubgroup,
      ← Submodule.fg_iff_addSubgroup_fg]
    exact IsNoetherian.noetherian _
  simpa only [map_subgroupOf_eq_of_le hs] using fg_map A.subtype h

/-- The union of all Noetherian normal subgroups. -/
def radical (G : Type*) [Group G] : Subgroup G where
  carrier := {x | ∃ S : Subgroup G, S.Normal ∧ Noeth S ∧ x ∈ S}
  one_mem' := ⟨⊥, inferInstance, fun S h => by rw [bot_unique h]; exact .bot, one_mem _⟩
  mul_mem' := by
    rintro x y ⟨S,sn,hs,hx⟩ ⟨T,tn,ht,hy⟩
    exact ⟨S ⊔ T, inferInstance, hs.sup ht, Subgroup.mem_sup_of_normal_right.mpr ⟨_,hx,_,hy,rfl⟩⟩
  inv_mem' := by
    rintro x ⟨S,sn,hs,hx⟩
    exact ⟨S,sn,hs,S.inv_mem hx⟩

instance radical_normal : (radical G).Normal := by
  constructor
  rintro x ⟨S,sn,hs,hx⟩ g
  exact ⟨S,sn,hs,sn.conj_mem x hx g⟩

lemma Noeth.le_radical {S : Subgroup G} [h : S.Normal] (hs : Noeth S) : S ≤ radical G :=
  fun _ hx => ⟨S,h,hs,hx⟩

lemma cover_finite {s : Set G} (hf : s.Finite) (hk : s ⊆ radical G) :
    ∃ N : Subgroup G, N.Normal ∧ Noeth N ∧ s ⊆ N := by
  induction s, hf using Set.Finite.induction_on with
  | empty => exact ⟨⊥, inferInstance, fun S h => by rw [bot_unique h]; exact .bot, Set.empty_subset _⟩
  | @insert x s _ _ ih =>
    obtain ⟨T,nt,ht,hm⟩ := ih (Set.Subset.trans (Set.subset_insert _ _) hk)
    obtain ⟨S,ns,hs,hx⟩ := hk (Set.mem_insert _ _)
    refine ⟨S ⊔ T, inferInstance, hs.sup ht, Set.insert_subset ?_ ?_⟩
    · exact (show S ≤ S ⊔ T from le_sup_left) hx
    · exact fun u hu => (show T ≤ S ⊔ T from le_sup_right) (hm hu)

lemma cover_subgroup {S : Subgroup G} (hs : S.FG) (hk : S ≤ radical G) :
    ∃ N : Subgroup G, N.Normal ∧ Noeth N ∧ S ≤ N := by
  obtain ⟨s,rfl,h⟩ := S.fg_iff.mp hs
  obtain ⟨N,n,hN,e⟩ := cover_finite h ((closure_le _).mp hk)
  exact ⟨N,n,hN,(closure_le _).mpr e⟩

end Roman
