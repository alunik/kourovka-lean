import Mathlib

/-!
# Powering conjugacy classes of a p-group

Choose an integer a generating the units modulo p. If an iterate of the
a-th power map fixes the class of a nonidentity element, the exponent of
that iterate is 1 modulo p. Every nonidentity cycle therefore has length
divisible by p-1. This works on any family of classes closed under powers
coprime to p, including the classes fixed by an ambient conjugation action.
-/

namespace Kourovka1489

namespace PowerOrbits

open Equiv Equiv.Perm Finset

variable {H : Type*} [Group H] {p : ℕ}

/-- The exponent of any conjugate power of a nontrivial element in a p-group
is congruent to 1 modulo p. -/
lemma exponent_eq_one [Fact p.Prime] (hH : IsPGroup p H) {x : H} (hx : x ≠ 1)
    {n : ℕ} (h : IsConj x (x ^ n)) : (n : ZMod p) = 1 := by
  obtain ⟨y, hy⟩ := isConj_iff.mp h
  have hiter (r : ℕ) : y ^ r * x * (y ^ r)⁻¹ = x ^ (n ^ r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      calc
        _ = y ^ r * (y * x * y⁻¹) * (y ^ r)⁻¹ := by
          rw [pow_succ y, mul_inv_rev]
          simp only [mul_assoc]
        _ = _ := by rw [hy, ← conj_pow, ih, ← pow_mul, pow_succ n]
  obtain ⟨k, hk⟩ := hH y
  have he : x ^ (n ^ (p ^ k)) = x ^ 1 := by
    rw [← hiter, hk, one_mul, inv_one, mul_one, pow_one]
  have hm : n ^ (p ^ k) ≡ 1 [MOD p] :=
    (pow_eq_pow_iff_modEq.mp he).of_dvd (hH.dvd_orderOf hx)
  have hz := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hm
  rwa [Nat.cast_pow, ZMod.pow_card_pow, Nat.cast_one] at hz

lemma primitive_exponent [Fact p.Prime] :
    ∃ a : ℕ, Nat.Coprime a p ∧ orderOf (a : ZMod p) = p - 1 := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  refine ⟨(u : ZMod p).val, ?_, ?_⟩
  · apply Nat.Coprime.symm
    apply (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    intro h
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [ZMod.natCast_zmod_val] at hz
    exact Units.ne_zero u hz
  · rw [ZMod.natCast_zmod_val, orderOf_units, hu, Nat.card_eq_fintype_card, ZMod.card_units]

/-- Raising to a power is well-defined on conjugacy classes. -/
def raise (a : ℕ) : ConjClasses H → ConjClasses H :=
  Quotient.lift (fun x : H => ConjClasses.mk (x ^ a))
    (fun _ _ h => ConjClasses.mk_eq_mk_iff_isConj.mpr (IsConj.pow a h))

lemma raise_mk (a : ℕ) (x : H) :
    raise a (ConjClasses.mk x) = ConjClasses.mk (x ^ a) := rfl

lemma raise_injective (hH : IsPGroup p H) {a : ℕ} (ha : Nat.Coprime a p) :
    Function.Injective (raise (H := H) a) := by
  intro c d
  obtain ⟨x, rfl⟩ := c.exists_rep
  obtain ⟨y, rfl⟩ := d.exists_rep
  rw [raise_mk, raise_mk, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff,
    ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  rintro ⟨g, hg⟩
  refine ⟨g, (hH.powEquiv ha.symm).injective ?_⟩
  rw [hH.powEquiv_apply, hH.powEquiv_apply, conj_pow, hg]

/-- Summing the lengths of the disjoint cycles. -/
lemma dvd_support {A : Type*} [Fintype A] [DecidableEq A] (σ : Perm A) (m : ℕ)
    (h : ∀ x, σ x ≠ x → ∀ n : ℕ, (σ ^ n) x = x → m ∣ n) :
    m ∣ σ.support.card := by
  rw [← sum_cycleType]
  apply Multiset.dvd_sum
  intro n hn
  obtain ⟨c, t, rfl, hct, hc, rfl⟩ := mem_cycleType_iff.mp hn
  have ho := hc.orderOf
  obtain ⟨x, hx, _⟩ := hc
  have ht : t x = x := (hct x).resolve_left hx
  apply h x
  · rwa [mul_apply, ht]
  · rw [hct.commute.mul_pow, mul_apply, pow_apply_eq_self_of_apply_eq_self ht, ← ho,
      pow_orderOf_eq_one, one_apply]

/-- If a permutation fixes the distinguished point and all returns at other
points occur at multiples of m, the cardinality is 1 modulo m. -/
lemma card_modEq_of_returns {A : Type*} [Finite A] (σ : Perm A) (x₀ : A)
    (h₀ : σ x₀ = x₀) (m : ℕ) (hm : 1 < m)
    (h : ∀ x, x ≠ x₀ → ∀ n : ℕ, (σ ^ n) x = x → m ∣ n) :
    Nat.card A ≡ 1 [MOD m] := by
  classical
  let := Fintype.ofFinite A
  have hs : σ.support = univ.erase x₀ := by
    ext x
    rw [mem_support, mem_erase, and_iff_left (mem_univ _)]
    constructor
    · exact fun hn he => hn (by rw [he, h₀])
    · intro hne he
      have hd : m ∣ 1 := h x hne 1 (by rw [pow_one, he])
      exact hm.not_ge (Nat.le_of_dvd Nat.one_pos hd)
  have hd := dvd_support σ m (fun x hx => h x (fun he => hx (by rw [he, h₀])))
  rw [hs, card_erase_of_mem (mem_univ x₀), card_univ] at hd
  have : Nonempty A := ⟨x₀⟩
  rw [Nat.card_eq_fintype_card]
  exact ((Nat.modEq_iff_dvd' (show 1 ≤ Fintype.card A from Fintype.card_pos)).mpr hd).symm

end PowerOrbits

open PowerOrbits

/-- Conjugacy classes closed under prime-to-p powers contribute a multiple
of p-1 after deleting the identity class. -/
theorem card_classes_modEq_one_of_pow {H : Type*} [Group H] [Finite H]
    {p : ℕ} (hp : p.Prime) (hH : IsPGroup p H) (s : ConjClasses H → Prop)
    (hone : s (ConjClasses.mk 1))
    (hpow : ∀ x : H, s (ConjClasses.mk x) → ∀ n : ℕ, Nat.Coprime n p →
      s (ConjClasses.mk (x ^ n))) :
    Nat.card {q // s q} ≡ 1 [MOD p - 1] := by
  classical
  by_cases h2 : p = 2
  · subst p
    exact Nat.modEq_one
  have hp2 := hp.two_le
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha, ho⟩ := primitive_exponent (p := p)
  have hstable : ∀ q, s q → s (raise a q) := by
    intro q
    obtain ⟨x, rfl⟩ := q.exists_rep
    exact fun hx => hpow x hx a ha
  let A := {q // s q}
  let f : A → A := fun q => ⟨raise a q.val, hstable q.val q.property⟩
  have hi : Function.Injective f := by
    intro q q' he
    exact Subtype.ext (raise_injective hH ha (congrArg Subtype.val he))
  let σ : Equiv.Perm A := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  let q₀ : A := ⟨ConjClasses.mk 1, hone⟩
  have hσ (q : A) : (σ q).val = raise a q.val := rfl
  have h₀ : σ q₀ = q₀ := by
    apply Subtype.ext
    rw [hσ]
    change raise a (ConjClasses.mk (1 : H)) = ConjClasses.mk 1
    rw [raise_mk, one_pow]
  apply card_modEq_of_returns σ q₀ h₀ (p - 1) (by omega)
  intro q hq n hn
  obtain ⟨x, hx⟩ := q.val.exists_rep
  have hx1 : x ≠ 1 := by
    intro he
    subst x
    exact hq (Subtype.ext hx.symm)
  have hiter (k : ℕ) : ((σ ^ k) q).val = ConjClasses.mk (x ^ (a ^ k)) := by
    induction k with
    | zero => rw [pow_zero, Equiv.Perm.one_apply, pow_zero, pow_one, hx]
    | succ k ih =>
      rw [pow_succ' σ, Equiv.Perm.mul_apply, hσ, ih, raise_mk, ← pow_mul, pow_succ a]
  have hc : IsConj x (x ^ (a ^ n)) := by
    rw [← ConjClasses.mk_eq_mk_iff_isConj, ← hiter, hn, hx]
  have hz := exponent_eq_one hH hx1 hc
  rw [Nat.cast_pow] at hz
  rw [← ho]
  exact orderOf_dvd_of_pow_eq_one hz

end Kourovka1489
