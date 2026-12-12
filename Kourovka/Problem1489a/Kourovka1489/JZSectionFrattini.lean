import Kourovka1489.JZSection

/-!
Elementary abelian quotients annihilate the Frattini subgroup. The special
case of exponent two only requires a hypothesis on squares.
-/

namespace Kourovka1489.JZSection

open scoped IsMulCommutative
open Subgroup

universe u

variable {G : Type u} [Group G] [Finite G] {p : ℕ}

private theorem add_complement (p : ℕ) [Fact p.Prime] (M : Type u)
    [AddCommGroup M] [Module (ZMod p) M] : ComplementedLattice (AddSubgroup M) :=
  (OrderIso.complementedLattice_iff (AddSubgroup.toZModSubmodule p (M := M))).mpr
    (inferInstanceAs (ComplementedLattice (Submodule (ZMod p) M)))

/-- A complementary subspace to the Frattini subgroup generates the whole
group, so the Frattini subgroup of an elementary abelian group is trivial. -/
theorem frattini_eq_bot_of_elementary (hp : p.Prime) [IsMulCommutative G]
    (he : ∀ x : G, x ^ p = 1) : frattini G = ⊥ := by
  let : Fact p.Prime := ⟨hp⟩
  let : Module (ZMod p) (Additive G) := AddCommGroup.zmodModule (by
    intro x
    apply Additive.toMul.injective
    rw [toMul_nsmul]
    exact he x.toMul)
  let : ComplementedLattice (AddSubgroup (Additive G)) := add_complement p (Additive G)
  let : ComplementedLattice (Subgroup G) :=
    (OrderIso.complementedLattice_iff Subgroup.toAddSubgroup).mpr inferInstance
  obtain ⟨W, hw⟩ := exists_isCompl (frattini G)
  have ht := frattini_nongenerating hw.symm.sup_eq_top
  have hb := hw.inf_eq_bot
  rwa [ht, inf_top_eq] at hb

/-- Universal containment for a normal subgroup with elementary abelian quotient. -/
theorem frattini_le_of_quotient_elementary (hp : p.Prime) (N : Subgroup G)
    [N.Normal] [IsMulCommutative (G ⧸ N)] (he : ∀ x : G ⧸ N, x ^ p = 1) :
    frattini G ≤ N := by
  have h := frattini_le_comap_frattini_of_surjective (QuotientGroup.mk'_surjective N)
  rwa [frattini_eq_bot_of_elementary hp he, MonoidHom.comap_bot, QuotientGroup.ker_mk'] at h

omit [Finite G] in
theorem quotient_exponent (N : Subgroup G) [N.Normal] (he : ∀ x : G, x ^ p ∈ N)
    (z : G ⧸ N) : z ^ p = 1 := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N z
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (he x)

/-- A normal subgroup containing all commutators and p-th powers contains Φ. -/
theorem frattini_le_of_powers_and_commutators (hp : p.Prime) (N : Subgroup G)
    [N.Normal] (he : ∀ x : G, x ^ p ∈ N) (hc : _root_.commutator G ≤ N) :
    frattini G ≤ N := by
  let : IsMulCommutative (G ⧸ N) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hc
  exact frattini_le_of_quotient_elementary hp N (quotient_exponent N he)

omit [Finite G] in
/-- Every group of exponent dividing two is abelian. -/
theorem commutative_of_squares (he : ∀ x : G, x ^ 2 = 1) : IsMulCommutative G := by
  have hi (x : G) : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by rw [← pow_two, he])
  refine ⟨⟨fun x y => ?_⟩⟩
  rw [← hi (x * y), mul_inv_rev, hi y, hi x]

/-- At p = 2 the commutator assumption follows from the square assumption. -/
theorem frattini_le_of_squares (N : Subgroup G) [N.Normal] (he : ∀ x : G, x ^ 2 ∈ N) :
    frattini G ≤ N := by
  let : IsMulCommutative (G ⧸ N) := commutative_of_squares (quotient_exponent N he)
  exact frattini_le_of_quotient_elementary Nat.prime_two N (quotient_exponent N he)

end Kourovka1489.JZSection
