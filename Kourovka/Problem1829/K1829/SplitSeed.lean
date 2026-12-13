import K1829.SplitLift

set_option autoImplicit false
namespace K1829.Split
open Subgroup

variable {F : GClass} {G : Type} [Group G]
variable {I : ℕ → Prop}

theorem fixed_free_of_nosplit {M P : Subgroup G} [M.Normal]
    (hc : ∀ v w : M, Commute v w)
    (hmin : ∀ N : Subgroup G, N.Normal → N ≤ M → N ≠ ⊥ → N = M)
    (hp : Side I (Nat.card P)) (hm : Side (fun r => ¬ I r) (Nat.card M))
    (hs : M ⊔ P = ⊤) (hnc : ¬ Cut I G) :
    FixedFree (M.normalizerMonoidHom.comp
      (inclusion (show P ≤ normalizer (M : Set G) from le_normalizer_of_normal))) := by
  intro v hv
  have hxy : ∀ g : G, Commute g (v : G) := by
    intro g
    have hmem : g ∈ M ⊔ P := by rw [hs]; exact mem_top _
    obtain ⟨x, hx, y, hy, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hmem
    have hxv : Commute x (v : G) := congrArg M.subtype (hc ⟨x,hx⟩ v).eq
    have hyv : y * (v : G) * y⁻¹ = (v : G) :=
      congrArg M.subtype (hv ⟨y,hy⟩)
    have hcomm : Commute y (v : G) := mul_inv_eq_iff_eq_mul.mp hyv
    exact hxv.mul_left hcomm
  let Z := Subgroup.zpowers (v : G)
  have hz : Z.Normal := by
    constructor
    intro w hw g
    obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
    rw [((hxy g).zpow_right n).mul_inv_cancel]
    exact Subgroup.mem_zpowers_iff.mpr ⟨n,rfl⟩
  by_contra hv1
  have hne : Z ≠ ⊥ := by
    intro hz0
    exact hv1 (Subtype.ext ((Subgroup.eq_bot_iff_forall Z).mp hz0 _ (Subgroup.mem_zpowers _)))
  have he : Z = M := hmin Z hz (Subgroup.zpowers_le.mpr v.property) hne
  apply hnc
  refine cut_of_commute hp hm hs ?_
  intro x hx y _
  have hxz : x ∈ Z := he.symm ▸ hx
  obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hxz
  exact ((hxy y).zpow_right n).symm

theorem cut_of_minimal [Finite G] (h : Rules F) (hi : Image F G)
    (hstable : Stable F I) (seed : SeedRule F)
    {M P : Subgroup G} [M.Normal]
    (hp : M.index.Prime) (hpi : I M.index)
    (hm : Side (fun r => ¬ I r) (Nat.card M)) (hmne : M ≠ ⊥)
    (hmin : ∀ N : Subgroup G, N.Normal → N ≤ M → N ≠ ⊥ → N = M)
    (hP : Nat.card P = M.index) (hMP : M.IsComplement' P) : Cut I G := by
  by_contra hnc
  have := image_solv h hi
  obtain ⟨⟨q,hq,hqm⟩,hc⟩ := minimal_pgroup hmne hmin
  have hM : Nontrivial M := M.nontrivial_iff_ne_bot.mpr hmne
  have : Fact q.Prime := ⟨hq⟩
  have hdq : q ∣ Nat.card M :=
    hqm.card_eq_or_dvd.resolve_left (fun e => hmne (Subgroup.card_eq_one.mp e))
  have hni : ¬ I q := hm q hq hdq
  have hneq : M.index ≠ q := fun he => hni (he ▸ hpi)
  have hps : Side I (Nat.card P) := by rw [hP]; exact side_prime hp hpi
  let φ := M.normalizerMonoidHom.comp
    (inclusion (show P ≤ normalizer (M : Set G) from le_normalizer_of_normal))
  have hff : FixedFree φ :=
    fixed_free_of_nosplit hc hmin hps hm hMP.sup_eq_top hnc
  let e := SemidirectProduct.mulEquivSubgroup hMP
  have him : Image F (M ⋊[φ] P) := image_surj hi e.symm.toMonoidHom e.symm.surjective
  have hrel := seed hp hq hneq hqm hc hM hP φ hff him
  have sp := image_spec hi hp M.index_dvd_card
  have sq := image_spec hi hq (hdq.trans M.card_subgroup_dvd_card)
  exact hni ((hstable M.index q sp sq hrel).mp hpi)

end K1829.Split
