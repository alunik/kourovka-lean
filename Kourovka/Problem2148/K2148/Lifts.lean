import K2148.Correction
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.OrderOfElement

/-!
# Conjugated lifts indexed by left cosets

In an infinite cyclic central extension, a lift of a power of h commutes
with the preimage of a subgroup of the form ⟨h⟩ × K for K finite. Hence
conjugating that lift gives an equivariant function on the left cosets.
-/

namespace K2148

open scoped commutatorElement

variable {E G : Type} [Group E] [Group G]
variable {p : E →* G} {z u v : E}

/-- In a central extension with torsion-free kernel, commuting projections
have commuting lifts if one projection has finite order. -/
theorem commute_lift_finite_power
    (hc : ∀ x, p x = 1 → ∀ y, Commute y x)
    (ht : ∀ x, p x = 1 → ∀ m : ℕ, 0 < m → x ^ m = 1 → x = 1)
    (hcomm : Commute (p u) (p v)) {m : ℕ} (hm : 0 < m) (hv : p v ^ m = 1) :
    Commute u v := by
  have hzero : p ⁅u, v⁆ = 1 := by rw [map_commutatorElement, hcomm.commutator_eq]
  have hcentral := hc _ hzero v
  have hpow : Commute u (v ^ m) := hc _ (by rw [map_pow, hv]) u
  apply commutatorElement_eq_one_iff_commute.mp
  apply ht _ hzero m hm
  rw [hcentral.commutatorElement_pow_right, hpow.commutator_eq]

private theorem cyclic_kernel_central
    (hz : ∀ x, Commute x z) (hker : p.ker ≤ Subgroup.zpowers z)
    (x : E) (hx : p x = 1) (y : E) : Commute y x := by
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hker (show x ∈ p.ker from hx))
  exact (hz y).zpow_right j

private theorem cyclic_kernel_torsionfree
    (hinf : ∀ j : ℤ, z ^ j = 1 → j = 0) (hker : p.ker ≤ Subgroup.zpowers z)
    (x : E) (hx : p x = 1) (m : ℕ) (hm : 0 < m) (hxm : x ^ m = 1) : x = 1 := by
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hker (show x ∈ p.ker from hx))
  rw [← zpow_natCast, ← zpow_mul] at hxm
  have hj := (mul_eq_zero.mp (hinf _ hxm)).resolve_right (Int.natCast_ne_zero_iff_pos.mpr hm)
  rw [hj, zpow_zero]

variable {H K : Subgroup G} {h : G} {n : ℕ}

/-- Only the product decomposition and commutation of h with K are needed.
No choice of a splitting of the central extension over K is required. -/
theorem lift_commutes_with_preimage [Finite K]
    (hp : Function.Surjective p) (hz : ∀ x, Commute x z)
    (hinf : ∀ j : ℤ, z ^ j = 1 → j = 0) (hker : p.ker ≤ Subgroup.zpowers z)
    (hK : ∀ k ∈ K, Commute h k)
    (hH : ∀ a ∈ H, ∃ j : ℤ, ∃ k ∈ K, a = h ^ j * k)
    (hu : p u = h ^ n) (x : E) (hx : p x ∈ H) : Commute u x := by
  have hc := cyclic_kernel_central hz hker
  have ht := cyclic_kernel_torsionfree hinf hker
  obtain ⟨d, hd⟩ := hp h
  have hdu : Commute d u := by
    have hd0 : p ((d ^ n)⁻¹ * u) = 1 := by
      rw [map_mul, map_inv, map_pow, hd, hu, inv_mul_cancel]
    simpa only [mul_inv_cancel_left] using
      ((Commute.refl d).pow_right n).mul_right (hc _ hd0 d)
  obtain ⟨j, k, hk, he⟩ := hH (p x) hx
  let y := (d ^ j)⁻¹ * x
  have hy : p y = k := by
    unfold y
    rw [map_mul, map_inv, map_zpow, hd, he, inv_mul_cancel_left]
  let b : K := ⟨k, hk⟩
  have hyfin : p y ^ orderOf b = 1 := by
    rw [hy]
    exact congrArg (fun a : K => (a : G)) (pow_orderOf_eq_one b)
  have hcomm : Commute (p u) (p y) := by
    rw [hu, hy]
    exact (hK k hk).pow_left n
  have huy := commute_lift_finite_power hc ht hcomm (orderOf_pos b) hyfin
  simpa only [y, mul_inv_cancel_left] using (hdu.symm.zpow_right j).mul_right huy

/-- The conjugated power is independent of both choices, the representative
of the coset and its lift through p. -/
theorem conjugate_eq_of_same_coset (hc : ∀ x, p x ∈ H → Commute u x)
    {w : E} (he : (QuotientGroup.mk (p v) : G ⧸ H) = QuotientGroup.mk (p w)) :
    v * u * v⁻¹ = w * u * w⁻¹ := by
  have hmem : p (v⁻¹ * w) ∈ H := by
    rw [map_mul, map_inv]
    exact QuotientGroup.eq.mp he
  calc
    _ = v * (u * (v⁻¹ * w)) * w⁻¹ := by group
    _ = _ := by rw [(hc _ hmem).eq]; group

/-- A representative formula. Its evaluation at any lifted representative
is established by cosetLift_mk. -/
noncomputable def cosetLift (p : E →* G) (hp : Function.Surjective p)
    (H : Subgroup G) (u : E) (U : G ⧸ H) : E :=
  let v := Function.surjInv hp U.out
  v * u * v⁻¹

theorem cosetLift_mk (hp : Function.Surjective p)
    (hc : ∀ x, p x ∈ H → Commute u x) (v : E) :
    cosetLift p hp H u (QuotientGroup.mk (p v)) = v * u * v⁻¹ := by
  unfold cosetLift
  apply conjugate_eq_of_same_coset hc
  rw [Function.surjInv_eq hp]
  exact QuotientGroup.out_eq' _

theorem cosetLift_one (hp : Function.Surjective p)
    (hc : ∀ x, p x ∈ H → Commute u x) :
    cosetLift p hp H u (QuotientGroup.mk 1) = u := by
  simpa using cosetLift_mk hp hc 1

theorem cosetLift_equivariant (hp : Function.Surjective p)
    (hc : ∀ x, p x ∈ H → Commute u x) :
    Correction.Equivariant p (cosetLift p hp H u) := by
  intro e U
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective U
  obtain ⟨v, rfl⟩ := hp a
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, ← map_mul, cosetLift_mk hp hc,
    cosetLift_mk hp hc]
  group

/-- On the power side beginning at a, the single mark has coset aH.
Its correction changes only the exponent. -/
theorem cosetLift_step_power (hp : Function.Surjective p)
    (hc : ∀ x, p x ∈ H → Commute u x) (a : G) (i k : ℤ) :
    Correction.step (cosetLift p hp H u) a [(QuotientGroup.mk a, i)] (u ^ k) =
      u ^ (k + i) := by
  simpa only [cosetLift_one hp hc, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] using
    Correction.step_power (cosetLift p hp H u) a (QuotientGroup.mk 1) i k

/-- The family of conjugates used in the polygon correction.
H need not be normal. The assertion even holds for n = 0. -/
theorem exists_coset_lifts [Finite K]
    (hp : Function.Surjective p) (hz : ∀ x, Commute x z)
    (hinf : ∀ j : ℤ, z ^ j = 1 → j = 0) (hker : p.ker ≤ Subgroup.zpowers z)
    (hK : ∀ k ∈ K, Commute h k)
    (hH : ∀ a ∈ H, ∃ j : ℤ, ∃ k ∈ K, a = h ^ j * k)
    (hu : p u = h ^ n) :
    ∃ f : G ⧸ H → E, Correction.Equivariant p f ∧ f (QuotientGroup.mk 1) = u ∧
      ∀ v : E, f (QuotientGroup.mk (p v)) = v * u * v⁻¹ := by
  have hc := lift_commutes_with_preimage hp hz hinf hker hK hH hu
  exact ⟨cosetLift p hp H u, cosetLift_equivariant hp hc, cosetLift_one hp hc,
    cosetLift_mk hp hc⟩

end K2148
