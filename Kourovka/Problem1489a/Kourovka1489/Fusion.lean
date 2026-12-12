import Mathlib

/-!
# Conjugacy classes above a central quotient

The map on conjugacy classes is surjective. Its identity fiber is the central
subgroup itself, and all other fibers are nonempty. For a central subgroup of
prime order, every fiber has either one element or as many elements as the subgroup.
-/

namespace Kourovka1489.Fusion

variable {G : Type*} [Group G] (C : Subgroup G) [C.Normal]

/-- The classes of `G` lying over the class `q` in the quotient. -/
abbrev ClassFiber (q : ConjClasses (G ⧸ C)) :=
  { a : ConjClasses G // ConjClasses.map (QuotientGroup.mk' C) a = q }

/-- The number of lifts of one quotient class. -/
noncomputable def liftCount (q : ConjClasses (G ⧸ C)) : ℕ :=
  Nat.card (ClassFiber C q)

theorem classFiber_nonempty (q : ConjClasses (G ⧸ C)) : Nonempty (ClassFiber C q) := by
  obtain ⟨a, ha⟩ := ConjClasses.map_surjective (QuotientGroup.mk'_surjective C) q
  exact ⟨⟨a, ha⟩⟩

theorem liftCount_pos [Finite G] (q : ConjClasses (G ⧸ C)) : 0 < liftCount C q :=
  Nat.card_pos_iff.mpr ⟨classFiber_nonempty C q, inferInstance⟩

private theorem mk_quot_eq_one_iff (x : G) :
    ConjClasses.mk (QuotientGroup.mk' C x) = 1 ↔ x ∈ C := by
  rw [ConjClasses.one_eq_mk_one, ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left,
    QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]

private theorem central_conj_eq {x y : G} (hx : x ∈ Subgroup.center G)
    (h : IsConj x y) : x = y := by
  obtain ⟨a, ha⟩ := isConj_iff.mp h
  rwa [Subgroup.mem_center_iff.mp hx a, mul_inv_cancel_right] at ha

/-- Multiplying a representative by all elements of `C` parametrizes its lifts. -/
def lifts (x : G) (z : C) :
    ClassFiber C (ConjClasses.mk (QuotientGroup.mk' C x)) :=
  ⟨ConjClasses.mk (x * z.val), by
    change ConjClasses.mk (QuotientGroup.mk' C (x * z.val)) = _
    have hz : QuotientGroup.mk' C z.val = 1 := (QuotientGroup.eq_one_iff z.val).mpr z.property
    rw [map_mul, hz, mul_one]⟩

theorem lifts_surjective (x : G) : Function.Surjective (lifts C x) := by
  rintro ⟨a, ha⟩
  obtain ⟨y, rfl⟩ := ConjClasses.exists_rep a
  change ConjClasses.mk (QuotientGroup.mk' C y) = ConjClasses.mk (QuotientGroup.mk' C x) at ha
  obtain ⟨u, hu⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp ha)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective C u
  have he : QuotientGroup.mk' C x = QuotientGroup.mk' C (g * y * g⁻¹) := by
    rw [map_mul, map_mul, map_inv, hu]
  obtain ⟨z, hz, h⟩ := (QuotientGroup.mk'_eq_mk' C).mp he
  refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
  change ConjClasses.mk (x * z) = ConjClasses.mk y
  exact ConjClasses.mk_eq_mk_iff_isConj.mpr (IsConj.symm (isConj_iff.mpr ⟨g, h.symm⟩))

/-- The identity class has exactly one lift for each element of the central subgroup. -/
theorem liftCount_one (hC : C ≤ Subgroup.center G) :
    liftCount C 1 = Nat.card C := by
  have hi : Function.Injective (lifts C 1) := by
    intro z w h
    have h' : ConjClasses.mk (1 * z.val) = ConjClasses.mk (1 * w.val) := congrArg Subtype.val h
    rw [one_mul, one_mul] at h'
    exact Subtype.ext (central_conj_eq (hC z.property)
      (ConjClasses.mk_eq_mk_iff_isConj.mp h'))
  have h := Nat.card_eq_of_bijective _ (show Function.Bijective (lifts C 1) from
    ⟨hi, lifts_surjective C 1⟩)
  rw [map_one, ← ConjClasses.one_eq_mk_one] at h
  exact h.symm

/-- Count the excess number of classes by summing the excess in each fiber. -/
theorem class_count_eq [Finite G] [Fintype (ConjClasses (G ⧸ C))] :
    Nat.card (ConjClasses G) = Nat.card (ConjClasses (G ⧸ C)) +
      ∑ q : ConjClasses (G ⧸ C), (liftCount C q - 1) := by
  have ht : Nat.card (ConjClasses G) = ∑ q : ConjClasses (G ⧸ C), liftCount C q := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv
      (ConjClasses.map (QuotientGroup.mk' C))), Nat.card_sigma]
    rfl
  calc
    _ = ∑ q : ConjClasses (G ⧸ C), (1 + (liftCount C q - 1)) := by
      rw [ht]
      refine Finset.sum_congr rfl fun q _ => ?_
      have := liftCount_pos C q
      omega
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        mul_one, Nat.card_eq_fintype_card]

variable [Finite G]

/-- Lower bound for the class number of a central extension. -/
theorem class_count_ge (hC : C ≤ Subgroup.center G) :
    Nat.card (ConjClasses (G ⧸ C)) + Nat.card C - 1 ≤ Nat.card (ConjClasses G) := by
  classical
  let := Fintype.ofFinite (ConjClasses (G ⧸ C))
  have hc := class_count_eq C
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 1), liftCount_one C hC] at hc
  omega

/-- Equality in the lower bound forces every nonidentity fiber to be a singleton. -/
theorem liftCount_eq_one_of_eq (hC : C ≤ Subgroup.center G)
    (he : Nat.card (ConjClasses G) = Nat.card (ConjClasses (G ⧸ C)) + Nat.card C - 1)
    {q : ConjClasses (G ⧸ C)} (hq : q ≠ 1) : liftCount C q = 1 := by
  classical
  let := Fintype.ofFinite (ConjClasses (G ⧸ C))
  have hc := class_count_eq C
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 1), liftCount_one C hC] at hc
  have hz : (∑ b ∈ Finset.univ.erase (1 : ConjClasses (G ⧸ C)),
      (liftCount C b - 1)) = 0 := by omega
  have hq0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz q
    (Finset.mem_erase.mpr ⟨hq, Finset.mem_univ q⟩)
  have := liftCount_pos C q
  omega

omit [Finite G] in
/-- A singleton fiber is precisely the fusion needed for the whole coset. -/
theorem isConj_mul_of_liftCount_eq_one {x : G}
    (h : liftCount C (ConjClasses.mk (QuotientGroup.mk' C x)) = 1)
    {z : G} (hz : z ∈ C) : IsConj x (x * z) := by
  have hs := (Nat.card_eq_one_iff_unique.mp h).1
  have he := hs.elim (lifts C x 1) (lifts C x ⟨z, hz⟩)
  have h' : ConjClasses.mk (x * 1) = ConjClasses.mk (x * z) := congrArg Subtype.val he
  rw [mul_one] at h'
  exact ConjClasses.mk_eq_mk_iff_isConj.mp h'

/-- In the equality case every element outside the kernel is conjugate to its
product with any element of the kernel. -/
theorem isConj_mul_of_eq (hC : C ≤ Subgroup.center G)
    (he : Nat.card (ConjClasses G) = Nat.card (ConjClasses (G ⧸ C)) + Nat.card C - 1)
    {x z : G} (hx : x ∉ C) (hz : z ∈ C) : IsConj x (x * z) :=
  isConj_mul_of_liftCount_eq_one C
    (liftCount_eq_one_of_eq C hC he (mt (mk_quot_eq_one_iff C x).mp hx)) hz

open scoped commutatorElement in
/-- Every kernel element is a commutator with a prescribed element outside the kernel. -/
theorem exists_commutator_of_eq (hC : C ≤ Subgroup.center G)
    (he : Nat.card (ConjClasses G) = Nat.card (ConjClasses (G ⧸ C)) + Nat.card C - 1)
    {x z : G} (hx : x ∉ C) (hz : z ∈ C) : ∃ g : G, ⁅x, g⁆ = z := by
  obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_mul_of_eq C hC he hx (C.inv_mem hz))
  refine ⟨g, ?_⟩
  rw [← commutatorElement_inv g x, commutatorElement_def, hg,
    Subgroup.mem_center_iff.mp (hC (C.inv_mem hz)) x, mul_inv_cancel_right, inv_inv]

/-- For a nontrivial central kernel the same equality identifies the entire center. -/
theorem center_eq_of_eq (hC : C ≤ Subgroup.center G) (hn : 1 < Nat.card C)
    (he : Nat.card (ConjClasses G) = Nat.card (ConjClasses (G ⧸ C)) + Nat.card C - 1) :
    Subgroup.center G = C := by
  refine le_antisymm ?_ hC
  intro x hx
  by_contra hx'
  have : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨z, hz⟩ := exists_ne (1 : C)
  have h := central_conj_eq hx (isConj_mul_of_eq C hC he hx' z.property)
  apply hz
  apply Subtype.ext
  change z.val = 1
  exact mul_left_cancel (h.symm.trans (mul_one x).symm)

omit [Finite G] in
private theorem isConj_times_central {x y z : G} (h : IsConj x y)
    (hz : z ∈ Subgroup.center G) : IsConj (x * z) (y * z) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u, ?_⟩
  change (u : G) * (x * z) = y * z * (u : G)
  rw [← mul_assoc, hu.eq, mul_assoc, Subgroup.mem_center_iff.mp hz (u : G), mul_assoc]

omit [Finite G] in
private theorem fusion_of_collision (hC : C ≤ Subgroup.center G) {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card C = p) (x : G)
    (hf : ¬Function.Injective (lifts C x)) (z : C) : IsConj x (x * z.val) := by
  obtain ⟨a, b, he, hne⟩ := Function.not_injective_iff.mp hf
  have h' : ConjClasses.mk (x * a.val) = ConjClasses.mk (x * b.val) := congrArg Subtype.val he
  have hc := isConj_times_central (ConjClasses.mk_eq_mk_iff_isConj.mp h')
    (hC (C.inv_mem a.property))
  rw [mul_inv_cancel_right, mul_assoc] at hc
  let g : C := b / a
  have hg : g ≠ 1 := div_ne_one.mpr hne.symm
  have hbase : IsConj x (x * g.val) := by
    simpa only [g, div_eq_mul_inv, Subgroup.coe_mul, Subgroup.coe_inv] using hc
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff z g).mp
    (mem_powers_of_prime_card hcard hg)
  induction n with
  | zero => rw [pow_zero, Subgroup.coe_one, mul_one]
  | succ n ih =>
    rw [pow_succ', Subgroup.coe_mul, ← mul_assoc]
    exact ih.trans (isConj_times_central hbase (hC (g ^ n).property))

omit [Finite G] in
/-- Over a central subgroup of prime order, a class lifts to one or to `p` classes. -/
theorem liftCount_eq_one_or_prime (hC : C ≤ Subgroup.center G) {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card C = p) (q : ConjClasses (G ⧸ C)) :
    liftCount C q = 1 ∨ liftCount C q = p := by
  obtain ⟨y, rfl⟩ := ConjClasses.exists_rep q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective C y
  by_cases hi : Function.Injective (lifts C x)
  · right
    exact (Nat.card_eq_of_bijective _ (show Function.Bijective (lifts C x) from
      ⟨hi, lifts_surjective C x⟩)).symm.trans hcard
  · left
    refine Nat.card_eq_one_iff_exists.mpr ⟨lifts C x 1, ?_⟩
    intro a
    obtain ⟨z, rfl⟩ := lifts_surjective C x a
    apply Subtype.ext
    change ConjClasses.mk (x * z.val) = ConjClasses.mk (x * 1)
    rw [mul_one]
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (fusion_of_collision C hC hp hcard x hi z).symm

/-- The number of quotient classes with precisely `p` lifts, including the identity. -/
noncomputable def splitCount (p : ℕ) : ℕ :=
  Nat.card { q : ConjClasses (G ⧸ C) // liftCount C q = p }

theorem splitCount_pos (hC : C ≤ Subgroup.center G) {p : ℕ} (hcard : Nat.card C = p) :
    0 < splitCount C p :=
  Nat.card_pos_iff.mpr ⟨⟨⟨1, (liftCount_one C hC).trans hcard⟩⟩, inferInstance⟩

/-- Exact class-number increment for a central kernel of prime order. -/
theorem class_count_prime (hC : C ≤ Subgroup.center G) {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card C = p) :
    Nat.card (ConjClasses G) = Nat.card (ConjClasses (G ⧸ C)) +
      (p - 1) * splitCount C p := by
  classical
  let := Fintype.ofFinite (ConjClasses (G ⧸ C))
  rw [class_count_eq C]
  apply congrArg (Nat.card (ConjClasses (G ⧸ C)) + ·)
  calc
    _ = ∑ q : ConjClasses (G ⧸ C), if liftCount C q = p then (p - 1) else 0 := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rcases liftCount_eq_one_or_prime C hC hp hcard q with hq | hq
      · simp [hq, hp.ne_one.symm]
      · simp [hq]
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      unfold splitCount
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem prime_sub_one_dvd_class_count_sub (hC : C ≤ Subgroup.center G) {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card C = p) :
    p - 1 ∣ Nat.card (ConjClasses G) - Nat.card (ConjClasses (G ⧸ C)) := by
  rw [class_count_prime C hC hp hcard, Nat.add_sub_cancel_left]
  exact dvd_mul_right _ _

end Kourovka1489.Fusion
