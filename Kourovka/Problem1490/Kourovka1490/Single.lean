import Kourovka1490.Reduction
import Kourovka1489.JZSectionDepth

namespace Kourovka1490
open Kourovka1489
open scoped commutatorElement
universe u
variable {G : Type u} [Group G] [Finite G] {p d : ℕ}

private def centralMod (G : Type u) [Group G] (d : ℕ) : Subgroup G :=
  (Subgroup.center («prefix» G (d+2))).comap (QuotientGroup.mk' (gamma G (d+2)))

private instance centralModNormal (G : Type u) [Group G] (d : ℕ) :
    (centralMod G d).Normal := by unfold centralMod; infer_instance

private theorem mem_centralMod {x : G} :
    x ∈ centralMod G d ↔ ∀ y : G, ⁅x,y⁆ ∈ gamma G (d+2) := by
  rw [centralMod, Subgroup.mem_comap, Subgroup.mem_center_iff]
  constructor
  · intro h y
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' (gamma G (d+2)) ⁅x, y⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact (h _).symm
  · intro h y
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (gamma G (d+2)) y
    rw [eq_comm, ← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (h z)

private theorem inside : gamma G (d+1) ≤ centralMod G d := by
  intro x hx
  exact mem_centralMod.mpr fun y =>
    Subgroup.commutator_mem_commutator hx (Subgroup.mem_top y)

private theorem comm_inside : ⁅centralMod G d, ⊤⁆ ≤ gamma G (d+2) := by
  apply Subgroup.commutator_le.mpr
  intro x hx y _
  exact mem_centralMod.mp hx y

/-- A singleton layer has no left radical before the final term. -/
theorem detect_single (hp : p.Prime) (hg : IsPGroup p G)
    (hd : d+1 < Group.nilpotencyClass G) (hw : width G p d = 1) :
    Detect G d := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := hg.isNilpotent
  let U := gamma G d ⊓ centralMod G d
  have hb : gamma G (d+1) ≤ U :=
    le_inf (Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ d)) inside
  have ht : U < gamma G d := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro he
    have hu : gamma G d ≤ centralMod G d := he ▸ (show U ≤ centralMod G d from inf_le_right)
    apply (gamma_lt G hd).not_ge
    change ⁅gamma G d, ⊤⁆ ≤ gamma G (d+2)
    exact (Subgroup.commutator_mono_left hu).trans comm_inside
  have he : gamma G (d+1) = U := by
    by_contra hn
    obtain ⟨m,hm⟩ := (hg.to_subgroup U).exists_card_eq
    have hl := Subgroup.card_lt_of_lt (lt_of_le_of_ne hb hn)
    have hr := Subgroup.card_lt_of_lt ht
    rw [hm, gamma_card G hp hg] at hl hr
    have hl' := (pow_lt_pow_iff_right₀ hp.one_lt).mp hl
    have hr' := (pow_lt_pow_iff_right₀ hp.one_lt).mp hr
    unfold width at hw
    omega
  intro x hx h
  rw [he]
  exact ⟨hx, mem_centralMod.mpr h⟩

/-- In a nonabelian group whose abelianization has order p²,
the first transition also has zero left radical. -/
theorem detect_first (hp : p.Prime) (hg : IsPGroup p G)
    (hd : 1 < Group.nilpotencyClass G) (hw : width G p 0 = 2) :
    Detect G 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := hg.isNilpotent
  intro x _ h
  by_contra hn
  have hs : gamma G 1 < centralMod G 0 :=
    lt_of_le_of_ne inside (fun he => hn (he.symm ▸ (mem_centralMod.mpr h)))
  let B := centralMod G 0
  obtain ⟨m,hm⟩ := (hg.to_subgroup B).exists_card_eq
  have hl := Subgroup.card_lt_of_lt hs
  change Nat.card (gamma G 1) < Nat.card B at hl
  rw [hm, gamma_card G hp hg] at hl
  have hl' := (pow_lt_pow_iff_right₀ hp.one_lt).mp hl
  have hi : B.relIndex (⊤ : Subgroup G) ≤ p := by
    have eq := B.relIndex_mul_card (⊤ : Subgroup G)
    rw [inf_top_eq, hm] at eq
    apply Nat.le_of_mul_le_mul_right _ (show 0 < p ^ m from pow_pos hp.pos m)
    rw [eq, ← pow_succ']
    change Nat.card (gamma G 0) ≤ _
    rw [gamma_card G hp hg]
    apply Nat.pow_le_pow_right hp.pos
    change weight G p 0 - weight G p 1 = 2 at hw
    omega
  have hc : ⁅(⊤ : Subgroup G), B⁆ ≤ gamma G 2 := by
    rw [Subgroup.commutator_comm]
    exact comm_inside
  apply (gamma_lt G hd).not_ge
  exact JZSection.commutator_le_of_cyclic hp ⊤ B (gamma G 2)
    ((Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G) (show 1 ≤ 2 by decide)).trans
      inside) (JZSection.relIndex_dvd_prime hp hg _ _ hi) hc

end Kourovka1490
