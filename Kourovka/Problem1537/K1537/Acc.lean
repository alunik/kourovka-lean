import K1537.Base
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Noetherian.Basic

/-! Ascending chain condition for subgroups of finitely generated nilpotent groups. -/

namespace K1537

open Subgroup
open scoped commutatorElement

private def SubgroupMax (G : Type*) [Group G] : Prop :=
  ∀ F : Set (Subgroup G), F.Nonempty → ∃ K ∈ F, ∀ J ∈ F, K ≤ J → J ≤ K

/-- The abelian case is the Noetherian property over the integers. -/
private theorem abelianMax (A : Type*) [CommGroup A] [Group.FG A] : SubgroupMax A := by
  let : Module.Finite ℤ (Additive A) :=
    Module.Finite.iff_addGroup_fg.mpr (GroupFG.iff_add_fg.mp ‹Group.FG A›)
  let e : Subgroup A ≃o Submodule ℤ (Additive A) :=
    Subgroup.toAddSubgroup.trans AddSubgroup.toIntSubmodule
  intro F hF
  obtain ⟨_, ⟨K, hK, rfl⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr
      (isNoetherian_of_isNoetherianRing_of_finite ℤ (Additive A)) _ (hF.image e)
  refine ⟨K, hK, ?_⟩
  intro J hJ hKJ
  exact (eq_of_le_of_not_lt hKJ fun hlt => hmax _ ⟨J, hJ, rfl⟩ (e.strictMono hlt)).ge

variable {G : Type*} [Group G]

/-- First maximize the image in the quotient, then the intersection with the kernel. -/
private theorem extensionMax (N : Subgroup G) [N.Normal]
    (hN : SubgroupMax N) (hQ : SubgroupMax (G ⧸ N)) : SubgroupMax G := by
  let p := QuotientGroup.mk' N
  let im : Subgroup G → Subgroup (G ⧸ N) := fun K => K.map p
  let res : Subgroup G → Subgroup N := fun K => K.comap N.subtype
  intro F hF
  obtain ⟨_, ⟨K, hK, rfl⟩, hm⟩ := hQ _ (hF.image im)
  let T : Set (Subgroup G) := {J | J ∈ F ∧ im K ≤ im J}
  have hT : T.Nonempty := ⟨K, hK, le_rfl⟩
  obtain ⟨_, ⟨L, hL, rfl⟩, hr⟩ := hN _ (hT.image res)
  refine ⟨L, hL.1, ?_⟩
  intro J hJ hLJ
  have hKJ : im K ≤ im J := hL.2.trans (map_mono hLJ)
  have hi : im J ≤ im L := (hm _ ⟨J, hJ, rfl⟩ hKJ).trans hL.2
  have hs : res J ≤ res L := hr _ ⟨J, ⟨hJ, hKJ⟩, rfl⟩ (comap_mono hLJ)
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_map.mp (hi (mem_map_of_mem p hy))
  have hn : y * x⁻¹ ∈ N := by
    apply (QuotientGroup.eq_one_iff _).mp
    change p (y * x⁻¹) = 1
    rw [map_mul, map_inv, hxy, mul_inv_cancel]
  have hd : (⟨y * x⁻¹, hn⟩ : N) ∈ res J := J.mul_mem hy (J.inv_mem (hLJ hx))
  exact (L.mul_mem_cancel_right (L.inv_mem hx)).mp (hs hd)

/-- To commute modulo a normal subgroup, it suffices that the generators commute there. -/
private theorem commClosureLe (s t : Set G) (N : Subgroup G) [N.Normal]
    (h : ∀ x ∈ s, ∀ y ∈ t, ⁅x, y⁆ ∈ N) : ⁅closure s, closure t⁆ ≤ N := by
  rw [← QuotientGroup.ker_mk' N, ← Subgroup.map_eq_bot_iff, map_commutator,
    commutator_eq_bot_iff_le_centralizer, MonoidHom.map_closure, MonoidHom.map_closure,
    centralizer_closure, closure_le]
  rintro _ ⟨x, hx, rfl⟩
  apply mem_centralizer_iff_commutator_eq_one'.mpr
  rintro _ ⟨y, hy, rfl⟩
  rw [← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr (h x hx y hy)

/-- Each lower central term is finitely generated modulo the next term. -/
private theorem layerGenerators [Group.FG G] (n : ℕ) :
    ∃ t : Set G, t.Finite ∧ t ⊆ (⊤ : Subgroup G).lowerCentralSeries n ∧
      (⊤ : Subgroup G).lowerCentralSeries n ≤
        closure t ⊔ (⊤ : Subgroup G).lowerCentralSeries (n + 1) := by
  obtain ⟨s, hs, hfin⟩ := Group.fg_iff.mp ‹Group.FG G›
  induction n with
  | zero =>
    refine ⟨s, hfin, fun _ _ => mem_top _, ?_⟩
    rw [hs]
    exact le_sup_left
  | succ n ih =>
    obtain ⟨t, ht, htL, hgen⟩ := ih
    let L := (⊤ : Subgroup G).lowerCentralSeries (n + 1)
    let w := Set.image2 (fun x y : G => ⁅x, y⁆) t s
    have hw : w ⊆ L := by
      rintro _ ⟨x, hx, y, _, rfl⟩
      exact commutator_mem_commutator (htL hx) (mem_top y)
    refine ⟨w, Set.Finite.image2 _ ht hfin, hw, ?_⟩
    let N : Subgroup G := closure w ⊔ ⁅L, (⊤ : Subgroup G)⁆
    have hNL : N ≤ L := sup_le ((closure_le L).mpr hw)
      ((⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_succ (n + 1)))
    have : N.Normal := commutator_top_right_le_iff.mp
      ((commutator_mono_left hNL).trans le_sup_right)
    have hsmall : ⁅closure t, (⊤ : Subgroup G)⁆ ≤ N := by
      rw [← hs]
      apply commClosureLe
      intro x hx y hy
      exact (show closure w ≤ N from le_sup_left)
        (subset_closure (show ⁅x, y⁆ ∈ w from ⟨x, hx, y, hy, rfl⟩))
    change L ≤ N
    refine (commutator_mono_left (K := (⊤ : Subgroup G)) hgen).trans ?_
    rw [commutator_sup_right]
    exact sup_le hsmall le_sup_right

/-- The final lower central term is a finitely generated abelian kernel. -/
private theorem maxOfLength (n : ℕ) (G : Type*) [Group G] [Group.FG G]
    (hn : (⊤ : Subgroup G).lowerCentralSeries n = ⊥) : SubgroupMax G := by
  induction n generalizing G with
  | zero =>
    have ht : (⊤ : Subgroup G) = ⊥ := hn
    intro F hF
    obtain ⟨K, hK⟩ := hF
    exact ⟨K, hK, fun _ _ _ => le_top.trans (ht.le.trans bot_le)⟩
  | succ n ih =>
    let N := (⊤ : Subgroup G).lowerCentralSeries n
    have : N.Normal := Subgroup.lowerCentralSeries_normal ⊤ n
    have : Group.FG N := by
      obtain ⟨t, ht, htN, hgen⟩ := layerGenerators (G := G) n
      rw [hn, sup_bot_eq] at hgen
      exact (Group.fg_iff_subgroup_fg N).mpr
        ((Subgroup.fg_iff N).mpr ⟨t, le_antisymm ((closure_le N).mpr htN) hgen, ht⟩)
    have hcentral : ⁅N, (⊤ : Subgroup G)⁆ = ⊥ := hn
    have : IsMulCommutative N := commutator_self_eq_bot_iff.mp
      (eq_bot_iff.mpr ((commutator_mono_right le_top).trans hcentral.le))
    have hmax : SubgroupMax N := by
      let : CommGroup N := { (inferInstance : Group N) with mul_comm := mul_comm' }
      exact abelianMax N
    apply extensionMax N hmax
    apply ih
    let p := QuotientGroup.mk' N
    have he := Subgroup.map_lowerCentralSeries (⊤ : Subgroup G) p n
    rw [map_top_of_surjective p (QuotientGroup.mk'_surjective N)] at he
    rw [← he, Subgroup.map_eq_bot_iff]
    exact (QuotientGroup.ker_mk' N).ge

theorem nil_acc (G : Type*) [Group G] [Group.FG G] [Group.IsNilpotent G]
    (F : Set (Subgroup G)) (hne : F.Nonempty) : ∃ K ∈ F, ∀ J ∈ F, K ≤ J → J ≤ K := by
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp ‹Group.IsNilpotent G›
  exact maxOfLength n G hn F hne

end K1537
