import K914.Family
import K914.Primary
import K914.Chart
import K914.RingTorsion

/-! The derived group of a reduced pair has the required prime support. -/

set_option autoImplicit false
namespace K914
universe u
variable {G : Type u} [Group G] {ι : Type} {F : ι → Subgroup G} {π : Set ℕ}

theorem Reduced.chart (h : Reduced π F) {i j : ι} (hij : i ≠ j) :
    ∃ (R : Type u) (_ : NonUnitalCommRing R), Nonempty (PairChart (F i) (F j) R) :=
  pair_chart (h.ab i) (h.ab j) (h.swap i j).fact (h.core hij) (h.core hij.symm)

theorem Reduced.derived (h : Reduced π F) {i j : ι} (hij : i ≠ j) :
    LocalPi π ⁅F i ⊔ F j, F i ⊔ F j⁆ := by
  have : IsMulCommutative ↥(⁅F i ⊔ F j, F i ⊔ F j⁆ : Subgroup G) :=
    pair_derived_isMulCommutative (h.ab i) (h.ab j) (h.swap i j).fact
  apply localPi_of_isMulCommutative
  obtain ⟨R, inst, ⟨C⟩⟩ := h.chart hij
  have hl (x : R) : PiElem π (C.a x) :=
    PiElem.of_map (F i).subtype (F i).subtype_injective (h.torsion i _ (C.a x).property)
  rw [← C.emb_range]
  rintro _ ⟨x,rfl⟩
  have ht := adjoint_torsion C.a C.a_inj C.a_adj (fun x => (hl x).1) x.toAdd
  apply PiElem.map (x := x)
  refine ⟨ht.1,fun q hq hd => ?_⟩
  exact (hl x.toAdd).2 q hq ((ht.2.2 q hq).mpr hd)

theorem Reduced.two (h : Reduced π F) {i j : ι} (hij : i ≠ j) (he : F i ⊔ F j = ⊤) :
    LocalPi π (⊤ : Subgroup G) := by
  have ht := h.derived hij
  rw [he] at ht
  refine localPi_of_ker_range (Abelianization.of : G →* Abelianization G)
    (by rw [Abelianization.ker_of]; exact ht) ?_
  apply localPi_of_isMulCommutative
  rintro _ ⟨x,rfl⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := (h.swap i j).fact x (by rw [he]; trivial)
  rw [map_mul]
  exact ((h.torsion i _ ha).map _).mul ((h.torsion j _ hb).map _) (Commute.all _ _)

theorem Reduced.of_le_one (h : Reduced π F) [Subsingleton ι] : LocalPi π (⊤ : Subgroup G) := by
  cases isEmpty_or_nonempty ι with
  | inl ht =>
    have ht' : (⊥ : Subgroup G) = ⊤ := by simpa using h.full
    rw [← ht']
    exact localPi_bot _ _
  | inr ht =>
    obtain ⟨i⟩ := ht
    have he : (⊤ : Subgroup G) ≤ F i := h.full ▸ (show iSup F ≤ F i from
      iSup_le fun j => le_of_eq (congrArg F (Subsingleton.elim j i)))
    exact (localPi_parts (F i) π (h.ab i)).mono (fun x hx => ⟨he hx,h.torsion i _ (he hx)⟩)

theorem Reduced.of_le_two (h : Reduced π F)
    (hpair : ∀ i j k : ι, i ≠ j → k = i ∨ k = j) : LocalPi π (⊤ : Subgroup G) := by
  cases subsingleton_or_nontrivial ι with
  | inl hi => exact h.of_le_one
  | inr hi =>
    obtain ⟨i,j,hij⟩ := exists_pair_ne ι
    apply h.two hij
    refine top_unique (h.full ▸ (show iSup F ≤ F i ⊔ F j from ?_))
    refine iSup_le fun k => ?_
    rcases hpair i j k hij with rfl | rfl
    · exact le_sup_left
    · exact le_sup_right

end K914
