import K348.Base
import Mathlib.GroupTheory.Schreier

set_option autoImplicit false
universe u

namespace K348

/-- Extensions of locally finite p-groups are locally finite p-groups. -/
theorem extension_p (p : ℕ) [Fact p.Prime] (G : Type u) [Group G] (N : Subgroup G)
    [N.Normal] (hn : LocFinP p N) (hq : LocFinP p (G ⧸ N)) : LocFinP p G := by
  constructor
  · intro g
    obtain ⟨a, ha⟩ := hq.1 (QuotientGroup.mk' N g)
    rw [← map_pow] at ha
    have h : g ^ p ^ a ∈ N := (QuotientGroup.eq_one_iff _).mp ha
    obtain ⟨b, hb⟩ := hn.1 ⟨_, h⟩
    refine ⟨a + b, ?_⟩
    rw [pow_add, pow_mul]
    exact congrArg (fun z : N => (z : G)) hb
  · intro H hH
    let f : H →* G ⧸ N := (QuotientGroup.mk' N).comp H.subtype
    have : Group.FG H := hH
    have hr : Finite f.range := hq.2 f.range ((Group.fg_iff_subgroup_fg _).mp inferInstance)
    refine f.finite_iff_finite_ker_range.mpr ⟨?_, hr⟩
    -- The finite image gives the kernel finite index, so Schreier applies.
    have : Group.FG f.ker := f.ker.fg_of_index_ne_zero
    let j : f.ker →* N := (H.subtype.comp f.ker.subtype).codRestrict N
      (fun x => (QuotientGroup.eq_one_iff _).mp (MonoidHom.mem_ker.mp x.property))
    have hj : Function.Injective j := fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : N => (z : G)) h))
    have : Finite j.range := hn.2 j.range ((Group.fg_iff_subgroup_fg _).mp inferInstance)
    exact Finite.of_injective j.rangeRestrict (MonoidHom.rangeRestrict_injective_iff.mpr hj)

end K348
