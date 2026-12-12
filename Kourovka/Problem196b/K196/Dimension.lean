import Mathlib.Algebra.Field.Rat
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimension count for finite quotients

On the functions constant on left cosets of a subgroup D, averaging
over the normal subgroup L splits off the functions constant on cosets
of D ⊔ L. The dimension of the kernel therefore measures the drop in
index on adjoining L.
-/

noncomputable section

namespace K196

open Module

namespace Dimension

variable {Q : Type*} [Group Q]

/-- Functions invariant under right multiplication by D. -/
def fixed (D : Subgroup Q) : Submodule ℚ (Q → ℚ) where
  carrier := { f | ∀ q : Q, ∀ d ∈ D, f (q * d) = f q }
  zero_mem' := by
    intro q d hd
    rfl
  add_mem' := by
    intro f g hf hg q d hd
    exact congrArg₂ (· + ·) (hf q d hd) (hg q d hd)
  smul_mem' := by
    intro a f hf q d hd
    exact congrArg (a * ·) (hf q d hd)

private def pull (D : Subgroup Q) : ((Q ⧸ D) → ℚ) →ₗ[ℚ] (Q → ℚ) where
  toFun f q := f (QuotientGroup.mk q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma fixed_finrank [Fintype Q] (D : Subgroup Q) :
    finrank ℚ (fixed D) = D.index := by
  classical
  let _ := Fintype.ofFinite (Q ⧸ D)
  have hinj : Function.Injective (pull D) := by
    intro f g h
    funext q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact congrFun h x
  have hrange : LinearMap.range (pull D) = fixed D := by
    ext f
    constructor
    · rintro ⟨g, rfl⟩ q d hd
      exact congrArg g (QuotientGroup.mk_mul_of_mem q hd)
    · intro hf
      refine ⟨fun a => f a.out, ?_⟩
      funext q
      change f (QuotientGroup.mk q : Q ⧸ D).out = f q
      obtain ⟨d, h⟩ := QuotientGroup.mk_out_eq_mul D q
      rw [h, hf q d d.property]
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi,
    Subgroup.index_eq_card, Nat.card_eq_fintype_card]

variable (L : Subgroup Q) [Fintype L]

/-- The D-fixed functions with zero sum on each L-coset. -/
def reduced (D : Subgroup Q) : Submodule ℚ (Q → ℚ) where
  carrier := { f | f ∈ fixed D ∧ ∀ q : Q, ∑ x : L, f (q * x.val) = 0 }
  zero_mem' := ⟨(fixed D).zero_mem, by simp⟩
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨(fixed D).add_mem hf hg, fun q => ?_⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib, hf', hg', add_zero]
  smul_mem' := by
    rintro a f ⟨hf, hf'⟩
    refine ⟨(fixed D).smul_mem a hf, fun q => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hf', mul_zero]

private def avg (f : Q → ℚ) (q : Q) : ℚ :=
  (Fintype.card L : ℚ)⁻¹ * ∑ x : L, f (q * x.val)

private lemma card_ne : (Fintype.card L : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

private lemma avg_fixed [L.Normal] (D : Subgroup Q) {f : Q → ℚ} (hf : f ∈ fixed D) :
    avg L f ∈ fixed (D ⊔ L) := by
  have hl : ∀ q : Q, ∀ l ∈ L, avg L f (q*l) = avg L f q := by
    intro q l h
    unfold avg
    congr 1
    apply Fintype.sum_equiv (Equiv.mulLeft (⟨l,h⟩ : L))
    intro x
    change f (q*l*x.val) = f (q*(l*x.val))
    rw [mul_assoc]
  have hd : ∀ q : Q, ∀ d ∈ D, avg L f (q*d) = avg L f q := by
    intro q d h
    unfold avg
    congr 1
    apply Fintype.sum_equiv (MulAut.conjNormal (H := L) d).toEquiv
    intro x
    change f (q*d*x.val) = f (q*(d*x.val*d⁻¹))
    rw [← hf (q * (d * x.val * d⁻¹)) d h, mul_assoc q _ d, inv_mul_cancel_right,
      mul_assoc]
  intro q a ha
  obtain ⟨d, hd', l, hl', rfl⟩ := Subgroup.mem_sup_of_normal_right.mp ha
  rw [← mul_assoc, hl _ _ hl', hd _ _ hd']

private lemma sum_fixed (D : Subgroup Q) {f : Q → ℚ} (hf : f ∈ fixed (D ⊔ L)) (q : Q) :
    (∑ x : L, f (q * x.val)) = (Fintype.card L : ℚ) * f q := by
  have he (x : L) := hf q x.val (show x.val ∈ D ⊔ L from Subgroup.mem_sup_right x.property)
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma space_split [L.Normal] (D : Subgroup Q) :
    reduced L D ⊔ fixed (D ⊔ L) = fixed D := by
  have hle : fixed (D ⊔ L) ≤ fixed D := by
    intro f hf q d hd
    exact hf q d (Subgroup.mem_sup_left hd)
  refine le_antisymm (sup_le (fun _ h => h.1) hle) ?_
  intro f hf
  have ha := avg_fixed L D hf
  refine Submodule.mem_sup.mpr ⟨f - avg L f, ⟨(fixed D).sub_mem hf (hle ha), ?_⟩,
    avg L f, ha, sub_add_cancel _ _⟩
  intro q
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_fixed L D ha]
  exact sub_eq_zero.mpr (mul_inv_cancel_left₀ (card_ne L) _).symm

private lemma disjoint_parts (D : Subgroup Q) :
    Disjoint (reduced L D) (fixed (D ⊔ L)) := by
  refine Submodule.disjoint_def.mpr ?_
  rintro f ⟨_, hf⟩ h
  funext q
  have hz := hf q
  rw [sum_fixed L D h q] at hz
  exact (mul_eq_zero.mp hz).resolve_left (card_ne L)

variable [Fintype Q]

lemma reduced_finrank [L.Normal] (D : Subgroup Q) :
    finrank ℚ (reduced L D) + (D ⊔ L).index = D.index := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (reduced L D) (fixed (D ⊔ L))
  rw [space_split L D, (disjoint_parts L D).eq_bot, finrank_bot, add_zero, fixed_finrank,
    fixed_finrank] at h
  exact h.symm

private lemma rel_ne_zero (Z U : Subgroup Q) : Z.relIndex U ≠ 0 :=
  (Z.subgroupOf U).index_ne_zero_of_finite

omit [Fintype L] in
/-- Passing to a quotient can only decrease the relative index. -/
private lemma rel_join_le [L.Normal] (Z U : Subgroup Q) :
    (Z ⊔ L).relIndex (U ⊔ L) ≤ Z.relIndex U := by
  have h := Subgroup.relIndex_le_of_le_left
    (Z.le_comap_map (QuotientGroup.mk' L)) (rel_ne_zero Z U)
  rw [Subgroup.relIndex_comap, Subgroup.relIndex_map_map, QuotientGroup.ker_mk'] at h
  exact h

lemma dim_bound [L.Normal] {Z U : Subgroup Q} (h : Z ≤ U) :
    Z.relIndex U * finrank ℚ (reduced L U) ≤ finrank ℚ (reduced L Z) := by
  have hz := reduced_finrank L Z
  have hi := Subgroup.relIndex_mul_index h
  rw [← reduced_finrank L U, Nat.mul_add] at hi
  have hj := Subgroup.relIndex_mul_index (show Z ⊔ L ≤ U ⊔ L from sup_le_sup_right h L)
  have hk := Nat.mul_le_mul_right (U ⊔ L).index (rel_join_le L Z U)
  omega

lemma two_le {Z U : Subgroup Q} (h : Z < U) : 2 ≤ Z.relIndex U := by
  have hn := rel_ne_zero Z U
  have ho : Z.relIndex U ≠ 1 := fun he => h.not_ge (Subgroup.relIndex_eq_one.mp he)
  omega

end Dimension

open Dimension

/-- If every Z-fixed vector with zero L-sums splits into a U-fixed
and a V-fixed vector with zero L-sums, then L is contained in Z,
provided the two relative indices are at least two and one is larger. -/
theorem ns_dim {Q : Type*} [Group Q] [Fintype Q]
    (L U V Z : Subgroup Q) [L.Normal] [Fintype L]
    (hu : Z < U) (hv : Z < V) (hb : 2 < Z.relIndex U ∨ 2 < Z.relIndex V)
    (hs : ∀ z : Q → ℚ, (∀ q : Q, ∀ d ∈ Z, z (q * d) = z q) →
      (∀ q : Q, ∑ x : L, z (q * x.val) = 0) →
      ∃ u v : Q → ℚ, z = u + v ∧ (∀ q : Q, ∀ d ∈ U, u (q * d) = u q) ∧
      (∀ q : Q, ∑ x : L, u (q * x.val) = 0) ∧
      (∀ q : Q, ∀ d ∈ V, v (q * d) = v q) ∧
      (∀ q : Q, ∑ x : L, v (q * x.val) = 0)) : L ≤ Z := by
  have hsub : reduced L Z ≤ reduced L U ⊔ reduced L V := by
    rintro z ⟨hz, hsum⟩
    obtain ⟨u, v, he, hu', hu'', hv', hv''⟩ := hs z hz hsum
    exact Submodule.mem_sup.mpr ⟨u, ⟨hu', hu''⟩, v, ⟨hv', hv''⟩, he.symm⟩
  have hadd := (Submodule.finrank_mono hsub).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have du := dim_bound L hu.le
  have dv := dim_bound L hv.le
  have hu₂ := (Nat.mul_le_mul_right _ (two_le hu)).trans du
  have hv₂ := (Nat.mul_le_mul_right _ (two_le hv)).trans dv
  have hz : finrank ℚ (reduced L Z) = 0 := by
    rcases hb with hb | hb
    · have hu₃ := (Nat.mul_le_mul_right _ (show 3 ≤ Z.relIndex U from hb)).trans du
      omega
    · have hv₃ := (Nat.mul_le_mul_right _ (show 3 ≤ Z.relIndex V from hb)).trans dv
      omega
  have hi := reduced_finrank L Z
  rw [hz, zero_add] at hi
  by_contra hn
  have hlt : Z < Z ⊔ L :=
    lt_of_le_not_ge le_sup_left (fun h => hn (le_trans le_sup_right h))
  exact (Subgroup.index_strictAnti hlt).ne hi

end K196
