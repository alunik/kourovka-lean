import K1845.Defs

/-!
In a class-two section with commutator subgroup of exponent dividing p,
all p-th powers centralize the section.
-/

noncomputable section
namespace K1845.Long
open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G] {p : ℕ}

theorem pow_center (A R : Subgroup G) [A.Normal] [R.Normal]
    (hcent : ⁅A,⁅A,A⁆⁆ ≤ R) (hpow : ∀ x ∈ ⁅A,A⁆, x^p ∈ R) :
    ∃ N : Subgroup G, N.Normal ∧ N ≤ A ∧ (∀ x ∈ A, x^p ∈ N) ∧ ⁅N,A⁆ ≤ R := by
  let π := QuotientGroup.mk' R
  let C := centralizer (A.map π : Set (G ⧸ R))
  have hπ (x : G) : π x = 1 ↔ x ∈ R := QuotientGroup.eq_one_iff x
  have : (A.map π).Normal :=
    Normal.map (inferInstance : A.Normal) π (QuotientGroup.mk'_surjective R)
  have : C.Normal := inferInstanceAs (centralizer (A.map π : Set (G ⧸ R))).Normal
  refine ⟨A ⊓ C.comap π, inferInstance, inf_le_left, ?_, ?_⟩
  · intro x hx
    refine ⟨A.pow_mem hx p, ?_⟩
    change π (x^p) ∈ C
    apply mem_centralizer_iff_commutator_eq_one'.mpr
    rintro _ ⟨y,hy,rfl⟩
    have hxy : ⁅x,y⁆ ∈ ⁅A,A⁆ := commutator_mem_commutator hx hy
    have hc : Commute (π x) ⁅π x,π y⁆ := by
      rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement,
        ← map_commutatorElement]
      exact (hπ _).mpr (hcent (commutator_mem_commutator hx hxy))
    rw [map_pow, ← hc.commutatorElement_pow_left, ← map_commutatorElement, ← map_pow]
    exact (hπ _).mpr (hpow _ hxy)
  · refine commutator_le.mpr ?_
    intro x hx y hy
    apply (hπ _).mp
    rw [map_commutatorElement]
    have hcx : π x ∈ C := hx.2
    exact (mem_centralizer_iff_commutator_eq_one'.mp hcx) (π y) ⟨y,hy,rfl⟩

theorem coord_pow_mem [Fact p.Prime] {i : ℕ} (d : Coord G p i) {x : G}
    (hx : x ∈ L G i) : x^p ∈ L G (i+1) := by
  have h (r : ℕ) : d.val (x^r) = r * d.val x := by
    induction r with
    | zero =>
      rw [pow_zero, Nat.cast_zero, zero_mul]
      exact (d.ker ((L G i).one_mem)).mpr ((L G (i+1)).one_mem)
    | succ r ih =>
      rw [pow_succ, d.mul ((L G i).pow_mem hx r) hx, ih, Nat.cast_succ, add_mul, one_mul]
  apply (d.ker ((L G i).pow_mem hx p)).mp
  rw [h, ZMod.natCast_self, zero_mul]

end K1845.Long
