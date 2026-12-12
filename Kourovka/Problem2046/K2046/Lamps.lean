import K2046.LampAction
import K2046.Tree
import K2046.SDTopology

noncomputable section
namespace K2046
open Topology Filter

abbrev M := Lamps V
instance lampTopology : TopologicalSpace M := ⊥
instance lampDiscrete : DiscreteTopology M := ⟨rfl⟩

abbrev shift := lampAct AutT.subtype
abbrev B := M ⋊[shift] L

lemma shift_continuous : Continuous fun p : L × M => shift p.1 p.2 := by
  apply continuous_prod_of_discrete_right.mpr
  intro m
  apply continuous_iff_continuousAt.mpr
  intro g
  have hev : ∀ᶠ h : L in 𝓝 g, ∀ v ∈ m.toAdd.support, h.1 v = g.1 v := by
    apply (eventually_all_finset _).mpr
    intro v _
    exact ((isOpen_discrete ({g.1 v} : Set V)).preimage (continuous_vertex v)).mem_nhds (show g.1 v ∈ ({g.1 v} : Set V) from rfl)
  apply (continuousAt_const (y := shift g m)).congr_of_eventuallyEq
  filter_upwards [hev] with h hh
  apply Multiplicative.toAdd.injective
  change (lampAct AutT.subtype h m).toAdd = (lampAct AutT.subtype g m).toAdd
  rw [lampAct_eq, lampAct_eq]
  exact Finsupp.mapDomain_congr hh

instance : IsTopologicalGroup B := sd_isTopologicalGroup shift shift_continuous

def A : Subgroup B := W.comap SemidirectProduct.rightHom
lemma mem_A (g : B) : g ∈ A ↔ g.right ∈ W := Iff.rfl

/-- The inverse has source sign equal to the target sign of the original motion. -/
def D : Subgroup B where
  carrier := {g | ∀ v, g.left.toAdd v = parity g.right⁻¹ v}
  one_mem' := by
    intro v
    change 0 = parity (1 : L)⁻¹ v
    simp
  mul_mem' := by
    intro g h hg hh v
    change g.left.toAdd v + h.left.toAdd (g.right⁻¹.1 v) = parity (g.right * h.right)⁻¹ v
    rw [hg, hh, mul_inv_rev, parity_mul, add_comm]
  inv_mem' := by
    intro g hg v
    change -(g.left.toAdd (g.right.1 v)) = parity (g.right⁻¹)⁻¹ v
    rw [hg, inv_inv]
    have h := parity_mul g.right⁻¹ g.right v
    rw [inv_mul_cancel, parity_one] at h
    exact neg_eq_of_add_eq_zero_right h.symm

lemma mem_D (g : B) : g ∈ D ↔ ∀ v, g.left.toAdd v = parity g.right⁻¹ v := Iff.rfl

lemma D_trivial {g : B} (hg : g ∈ D) (he : g.right = 1) : g = 1 := by
  refine SemidirectProduct.ext ?_ he
  apply Multiplicative.toAdd.injective
  ext v
  change g.left.toAdd v = 0
  rw [(mem_D g).mp hg, he, inv_one, parity_one]

def pointGroup (J : Subgroup L) : Subgroup B := J.map SemidirectProduct.inr

lemma mem_pointGroup (J : Subgroup L) (g : B) :
    g ∈ pointGroup J ↔ g.left = 1 ∧ g.right ∈ J := by
  constructor
  · rintro ⟨l,hl,rfl⟩
    exact ⟨rfl,hl⟩
  · rintro ⟨hl,hr⟩
    exact ⟨_,hr,SemidirectProduct.ext hl.symm rfl⟩

lemma coset_pointGroup (J : Subgroup L) (d g : B) :
    d⁻¹ * g ∈ pointGroup J ↔ d.left = g.left ∧ d.right⁻¹ * g.right ∈ J := by
  rw [mem_pointGroup]
  change (shift d.right⁻¹ d.left⁻¹ * shift d.right⁻¹ g.left = 1 ∧ _) ↔ _
  rw [← map_mul, map_eq_one_iff _ (shift d.right⁻¹).injective, inv_mul_eq_one]
  rfl

lemma W_domain (g : L) : ∃! w : W, w.val⁻¹ * g ∈ K := by
  have he (w : L) : w⁻¹ * g ∈ K ↔ w.1 root = g.1 root := by
    change w.1.symm (g.1 root) = root ↔ _
    rw [Equiv.symm_apply_eq, eq_comm]
  refine ⟨⟨translate (g.1 root),translate_mem _⟩, (he _).mpr (translate_root _), ?_⟩
  intro w hw
  exact Subtype.ext (W_ext w.2 (translate_mem _) (((he _).mp hw).trans (translate_root _).symm))

lemma A_domain (g : B) : ∃! a : A, a.val⁻¹ * g ∈ pointGroup K := by
  obtain ⟨w,hw,hu⟩ := W_domain g.right
  refine ⟨⟨⟨g.left,w.val⟩,w.2⟩,(coset_pointGroup _ _ _).mpr ⟨rfl,hw⟩,?_⟩
  intro a ha
  obtain ⟨hl,hr⟩ := (coset_pointGroup _ _ _).mp ha
  exact Subtype.ext (SemidirectProduct.ext hl
    (congrArg Subtype.val (hu ⟨a.val.right,a.property⟩ hr)))

end K2046
