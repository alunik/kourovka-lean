import K2047.GlueLine
import K2047.GluePrefix

/-! Completion of the four prefix and three transfer homeomorphisms. -/
noncomputable section
open Set

namespace K2047
namespace Glue

private theorem sepLB : Disjoint L B := by
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,e⟩
  cases e

private theorem coverLB : L ∪ B = univ := range_inl_union_range_inr

private theorem clsC (b : Bool) : IsClopen (C b) := by
  have hc : IsClopen {x : Bits | x 0 = b} :=
    (isClopen_discrete ({b} : Set Bool)).preimage (continuous_apply 0)
  exact ⟨isClosedMap_inr _ hc.isClosed, isOpenMap_inr _ hc.isOpen⟩

private theorem subC (b : Bool) : C b ⊆ B := image_subset_range _ _

private theorem sepC : Disjoint (C false) (C true) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  have e' : y = x := Sum.inr.inj e
  subst y
  exact Bool.false_ne_true ((show x 0 = false from hx).symm.trans hy)

private theorem coverC : C false ∪ C true = B := by
  apply Subset.antisymm (union_subset (subC false) (subC true))
  rintro _ ⟨x,rfl⟩
  cases h : x 0 with
  | false => exact Or.inl ⟨x,h,rfl⟩
  | true => exact Or.inr ⟨x,h,rfl⟩

theorem prefixHomeo (iso : IsoSupply) (b c : Bool) :
    ∃ h : X ≃ₜ X, Prescribed (.inl (b,c)) h ∧
    (∀ x : Bits, x 0 = b → h (.inr x) = .inr (prep c x)) ∧ h ⁻¹' L = L := by
  let a : A := .inl (b,c)
  obtain ⟨f,p,fp⟩ := linePatch a
  obtain ⟨g,q,eqg⟩ := p.fill iso (show IsClopen L from isClopen_range_inl)
    (dom_sub a) (ran_sub a) (dom_gap a) (ran_gap a)
  obtain ⟨k,ck,bk,pk⟩ := makePrefix iso b c
  have r : Patch B B k := ⟨isClopen_range_inr, isClopen_range_inr, ck, bk⟩
  obtain ⟨h,hl,hb⟩ := q.finish r sepLB sepLB coverLB coverLB
  refine ⟨h,fp.extend ((hl.mono (dom_sub a)).trans eqg),?_,?_⟩
  · intro x hx
    exact (hb (show Sum.inr x ∈ B from ⟨x,rfl⟩)).trans (pk x hx)
  · ext x
    change h x ∈ L ↔ x ∈ L
    constructor
    · intro hx
      have allx : x ∈ L ∪ B := coverLB.symm ▸ mem_univ x
      rcases allx with hxl | hxb
      · exact hxl
      · rw [hb hxb] at hx
        exact False.elim (disjoint_left.mp sepLB hx (bk.mapsTo hxb))
    · intro hx
      rw [hl hx]
      exact q.bij.mapsTo hx

/-- The free part of the line domain moves to the zero cylinder. Its
corresponding free range receives that cylinder. The one cylinder is fixed. -/
theorem transferHomeo (iso : IsoSupply) (i : Fin 3) :
    ∃ h : X ≃ₜ X, Prescribed (.inr i) h ∧
    (h ⁻¹' L ⊆ L ∪ C false) ∧ MapsTo h (L \ dom (.inr i)) B ∧
    ∀ x ∈ C true, h x = x := by
  let a : A := .inr i
  have l : IsClopen L := isClopen_range_inl
  have nc : (C false).Nonempty := ⟨_, fun _ => false, rfl, rfl⟩
  obtain ⟨f,p,fp⟩ := linePatch a
  obtain ⟨g,q⟩ := fromIso iso (l.diff p.src) (dom_gap a) (clsC false) nc
  obtain ⟨k,r⟩ := fromIso iso (clsC false) nc (l.diff p.dst) (ran_gap a)
  have fixed : Patch (C true) (C true) id :=
    ⟨clsC true, clsC true, continuous_id.continuousOn, bijOn_id _⟩
  obtain ⟨u,pu,uf,ug⟩ := p.join q disjoint_sdiff_right
    (disjoint_of_subset (ran_sub a) (subC false) sepLB)
  rw [union_sdiff_cancel (dom_sub a)] at pu
  obtain ⟨v,pv,vk,vi⟩ := r.join fixed sepC
    (disjoint_of_subset sdiff_subset (subC true) sepLB)
  rw [coverC] at pv
  have sep : Disjoint (ran a ∪ C false) (L \ ran a ∪ C true) :=
    disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr
        ⟨disjoint_sdiff_right, disjoint_of_subset (ran_sub a) (subC true) sepLB⟩,
      disjoint_union_right.mpr
        ⟨disjoint_of_subset (subC false) sdiff_subset sepLB.symm, sepC⟩⟩
  have cover : ran a ∪ C false ∪ (L \ ran a ∪ C true) = univ := by
    rw [union_union_union_comm, union_sdiff_cancel (ran_sub a), coverC, coverLB]
  obtain ⟨h,hl,hb⟩ := pu.finish pv sepLB sep coverLB cover
  have fix (x : X) (hx : x ∈ C true) : h x = x :=
    (hb (subC true hx)).trans (vi hx)
  refine ⟨h, fp.extend ((hl.mono (dom_sub a)).trans uf), ?_, ?_, fix⟩
  · intro x hx
    change h x ∈ L at hx
    have allx : x ∈ L ∪ (C false ∪ C true) := by rw [coverC,coverLB]; exact mem_univ x
    rcases allx with xl | xz | xo
    · exact Or.inl xl
    · exact Or.inr xz
    · rw [fix x xo] at hx
      exact Or.inl hx
  · intro x hx
    rw [hl hx.1, ug hx]
    exact subC false (q.bij.mapsTo hx)

end Glue

open Glue

/-- Seven global homeomorphisms realizing the line, prefix and transfer rules. -/
theorem generators (iso : ∀ s t : Set X, IsClopen s → s.Nonempty → IsClopen t →
    t.Nonempty → Nonempty (s ≃ₜ t)) : ∃ f : Gen, follows f ∧ prefixes f ∧ transfers f := by
  choose p hp using prefixHomeo iso
  choose t ht using transferHomeo iso
  let f : Gen := Sum.elim (fun bc => p bc.1 bc.2) t
  have hf (a : A) : Prescribed a (f a) := by
    rcases a with ⟨b,c⟩ | i
    · exact (hp b c).1
    · exact (ht i).1
  refine ⟨f, ⟨fun a => (hf a).1, fun a => (hf a).2⟩,
    ⟨fun b c => (hp b c).2.1, fun b c => (hp b c).2.2⟩,
    fun i => (ht i).2.1, ?_, fun i => (ht i).2.2.2⟩
  intro x hx
  obtain ⟨i,hi⟩ := transferCover x hx
  exact ⟨i, (ht i).2.2.1 hi⟩

end K2047
