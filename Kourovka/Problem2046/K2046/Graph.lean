import K2046.Restricted
import K2046.Lattice

/-! Coupling a lattice to a compact permutation action preserves an exact domain. -/
noncomputable section
namespace K2046

variable (I : Type) {L : Type} [Group L] (K : Subgroup L)
    (H : Type) [Group H] [MulAction H I] (W : Subgroup L)
    {B : Type} [Group B] (A : Subgroup B) (ι : A →* H)

def graphLattice : Subgroup (RH I K H × B) where
  carrier := {g | g.1.left ∈ rpE I K W ∧ ∃ a : A, g.2 = a.val ∧ g.1.right = ι a}
  one_mem' := ⟨(rpE I K W).one_mem,1,rfl,(map_one ι).symm⟩
  mul_mem' := by
    rintro g h ⟨hg,a,ha,he⟩ ⟨hh,b,hb,hf⟩
    refine ⟨(rpE I K W).mul_mem hg (rpE_reindex I K H W g.1.right hh), a*b, ?_, ?_⟩
    · change g.2 * h.2 = a.val * b.val
      rw [ha,hb]
    · change g.1.right * h.1.right = _
      rw [map_mul,he,hf]
  inv_mem' := by
    rintro g ⟨hg,a,ha,he⟩
    refine ⟨rpE_reindex I K H W g.1.right⁻¹ ((rpE I K W).inv_mem hg),a⁻¹,?_,?_⟩
    · exact congrArg Inv.inv ha
    · exact (congrArg Inv.inv he).trans (map_inv ι a).symm

lemma graph_members {g : RH I K H × B} :
    g ∈ graphLattice I K H W A ι ↔
    g.1.left ∈ rpE I K W ∧ ∃ a : A, g.2 = a.val ∧ g.1.right = ι a := Iff.rfl

variable [TopologicalSpace L] [TopologicalSpace H] [CompactSpace H] [TopologicalSpace B]

lemma graph_domain {J : Subgroup B} (hA : ExactDomain A J)
    (hc : IsCompact (K : Set L)) (ho : IsOpen (K : Set L))
    (hw : ∀ g : L, ∃! w : W, w.val⁻¹ * g ∈ K) :
    ExactDomain (graphLattice I K H W A ι) ((rhStab I K H).prod J) := by
  refine ⟨(rhStab_isCompact I K H hc).prod hA.1,
    (rhStab_isOpen I K H ho).prod hA.2.1, ?_⟩
  intro g
  obtain ⟨a,ha,ua⟩ := hA.2.2 g.2
  obtain ⟨e,he,ue⟩ := rpE_decomp I K W hw g.1.left
  let γ : RH I K H × B := (⟨e.val,ι a⟩,a.val)
  have hγ : γ ∈ graphLattice I K H W A ι := ⟨e.2,a,rfl,rfl⟩
  refine ⟨⟨γ,hγ⟩,⟨(coset_rhStab I K H γ.1 g.1).mpr he,ha⟩,?_⟩
  rintro ⟨d,hd⟩ h
  obtain ⟨hr,b,hb,hf⟩ := (graph_members I K H W A ι).mp hd
  have h₁ : d.1⁻¹ * g.1 ∈ rhStab I K H := h.1
  have h₂ : d.2⁻¹ * g.2 ∈ J := h.2
  have he' : (⟨d.1.left,hr⟩ : rpE I K W) = e := ue _ ((coset_rhStab I K H _ _).mp h₁)
  have ha' : b = a := ua b (by change b.val⁻¹ * g.2 ∈ J; rwa [← hb])
  exact Subtype.ext (Prod.ext (SemidirectProduct.ext (congrArg Subtype.val he')
    (hf.trans (congrArg ι ha'))) (hb.trans (congrArg Subtype.val ha')))

end K2046
