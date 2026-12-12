import K2046.Graph
import K2046.Detector
import K2046.Domains
import K2046.Ends
import K2046.FreeLocus

/-! The two discrete subgroups of the same ambient group. -/
noncomputable section
namespace K2046
open TopologicalSpace

abbrev R := RP Slot K
abbrev F := RH Slot K H
abbrev G := F × B
abbrev X := (Slot → Y) × Y
abbrev E := rpE Slot K W

instance : Countable M := Countable.of_equiv (V →₀ ZMod 2) Multiplicative.ofAdd

instance : LocallyCompactSpace R := rp_locallyCompactSpace Slot K open_K compact_K
instance : SecondCountableTopology R := rp_secondCountableTopology Slot K open_K
instance : IsTopologicalGroup F := rh_isTopologicalGroup Slot K H open_K

instance : MulAction B Y where
  smul b y := b.right • y
  one_smul := one_smul L
  mul_smul b c := mul_smul b.right c.right

instance : ContinuousSMul B Y where
  continuous_smul := ((sd_continuous_right shift).comp continuous_fst).smul continuous_snd

instance : MulAction G X where
  smul g x := (g.1 • x.1,g.2 • x.2)
  one_smul x := Prod.ext (one_smul F x.1) (one_smul B x.2)
  mul_smul g h x := Prod.ext (mul_smul g.1 h.1 x.1) (mul_smul g.2 h.2 x.2)

instance : ContinuousSMul G X where
  continuous_smul := (continuous_fst.fst.smul continuous_snd.fst).prodMk
    (continuous_fst.snd.smul continuous_snd.snd)

def Γ₁ : Subgroup G := graphLattice Slot K H W A detector
def Γ₂ : Subgroup G := graphLattice Slot K H W D 1

lemma exact₁ : ExactDomain Γ₁ ((rhStab Slot K H).prod (pointGroup K)) :=
  by
    unfold Γ₁
    exact graph_domain Slot K H W A (ι := detector) exactA compact_K open_K W_domain

lemma exact₂ : ExactDomain Γ₂ ((rhStab Slot K H).prod (pointGroup edgeK)) :=
  graph_domain Slot K H W D 1 exactD compact_K open_K W_domain

def TopFree {T : Type} [Group T] (Z : Type) [TopologicalSpace Z] [MulAction T Z]
    (Δ : Subgroup T) : Prop := Dense {z : Z | ∀ g ∈ Δ, g • z = z → g = (1 : T)}

def FaithfulOn {T : Type} [Group T] (Z : Type) [MulAction T Z] (Δ : Subgroup T) : Prop :=
  ∀ g ∈ Δ, (∀ z : Z, g • z = z) → g = 1

theorem first_free : TopFree X Γ₁ := by
  have : Countable Γ₁ := exact₁.countable
  have : BaireSpace X := BaireSpace.of_t2Space_locallyCompactSpace
  refine dense_free_locus (I := Slot) (Y := Y) (Z := Y) Γ₁ (fun y => dense_compl_singleton y) ?_
  intro g hg hn
  obtain ⟨he,a,ha,hh⟩ := (graph_members Slot K H W A detector).mp hg
  by_cases hk : g.1.right = 1
  · right
    have ha₁ : a = 1 := detector_injective (hh.symm.trans (hk.trans (map_one _).symm))
    have hne : ∃ i, g.1.left i ≠ 1 := by
      by_contra! h
      exact hn (Prod.ext (SemidirectProduct.ext (by apply RestrictedProduct.ext; exact h) hk)
        (ha.trans (congrArg Subtype.val ha₁)))
    obtain ⟨i,hi⟩ := hne
    refine ⟨i,fun y => g.1.left i • y,?_,?_⟩
    · apply dense_iff_inter_open.mpr
      intro s hs hne
      by_contra h
      exact hi (W_end_free _ (he.1 i) s hs hne fun y hy =>
        Classical.byContradiction fun hh => h ⟨y,hy,hh⟩)
    · intro x
      change g.1.left i • x.1 (g.1.right⁻¹ • i) = g.1.left i • x.1 i
      have e : (1 : H)⁻¹ = 1 := by funext n; exact inv_one
      rw [hk, e]
      exact congrArg (fun j : Slot => g.1.left i • x.1 j) (one_smul H i)
  · left
    have h : ∃ i : Slot, i ≠ g.1.right⁻¹ • i := by
      by_contra! h
      have e : g.1.right⁻¹ = 1 := slots_faithful _ fun i => (h i).symm
      apply hk
      funext n
      exact inv_eq_one.mp (congrFun e n)
    obtain ⟨i,hi⟩ := h
    exact ⟨i,_,fun y => g.1.left i • y,hi,fun _ => rfl⟩

theorem first_faithful : FaithfulOn X Γ₁ := by
  intro g hg h
  obtain ⟨x,hx⟩ := Dense.nonempty (show Dense _ from first_free)
  exact hx g hg (h x)

theorem second_faithful : FaithfulOn X Γ₂ := by
  intro g hg h
  obtain ⟨_,d,hd,hk⟩ := (graph_members Slot K H W D 1).mp hg
  change g.1.right = 1 at hk
  have hD : g.2 ∈ D := hd.symm ▸ d.property
  refine Prod.ext (SemidirectProduct.ext ?_ hk) (D_trivial hD (end_faithful _ ?_))
  · apply RestrictedProduct.ext
    intro i
    apply end_faithful
    intro y
    exact congrArg (fun x : X => x.1 i) (h (fun _ => y,y))
  · intro y
    exact congrArg Prod.snd (h (fun _ => y,y))

lemma find_open_fix : ∃ d ∈ D, d ≠ (1 : B) ∧
    ∃ s : Set Y, IsOpen s ∧ s.Nonempty ∧ ∀ y ∈ s, d • y = y := by
  classical
  obtain ⟨l,hl,hp,s,hs,hne,hfix⟩ := end_open_fix
  let d : B := ⟨Multiplicative.ofAdd (Finsupp.single root (parity l root)),l⁻¹⟩
  refine ⟨d, (mem_D _).mpr ?_, fun h => hl (inv_eq_one.mp (congrArg SemidirectProduct.right h)),
    s, hs, hne, ?_⟩
  · intro v
    change Finsupp.single root (parity l root) v = parity (l⁻¹)⁻¹ v
    rw [inv_inv]
    by_cases hv : v = root
    · subst v; rw [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne hv]
      exact (hp v hv).symm
  · exact fun y hy => inv_smul_eq_iff.mpr (hfix y hy).symm

theorem second_not_free : ¬ TopFree X Γ₂ := by
  obtain ⟨d,hd,hn,s,hs,⟨y,hy⟩,hfix⟩ := find_open_fix
  intro h
  obtain ⟨x,hx,hfree⟩ := dense_iff_inter_open.mp h _ (hs.preimage (continuous_snd (X := Slot → Y)))
    ⟨(fun _ => y,y),hy⟩
  have hg : ((1,d) : G) ∈ Γ₂ := ⟨E.one_mem,⟨d,hd⟩,rfl,rfl⟩
  exact hn (congrArg Prod.snd (hfree _ hg (Prod.ext (one_smul F x.1) (hfix _ hx))))

end K2046
