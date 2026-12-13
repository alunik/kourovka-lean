import K629.Base

set_option autoImplicit false
noncomputable section
namespace K629

open Subgroup

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem embedSylow {L : Type*} [Group L] [Finite L] (hL : Nat.card L ∣ 672)
    (P : Sylow 7 L) :
    ∃ e : P →* Multiplicative F, Function.Injective e := by
  have hcard : Nat.card P ∣ 7 := by
    have h : Nat.card P ∣ 672 := P.card_subgroup_dvd_card.trans hL
    obtain ⟨n, hn⟩ := P.isPGroup.exists_card_eq
    rw [hn] at h ⊢
    by_cases hsmall : n ≤ 1
    · simpa using pow_dvd_pow (7 : ℕ) hsmall
    have h49 : (7 : ℕ)^2 ∣ 672 := (pow_dvd_pow 7 (by omega : 2 ≤ n)).trans h
    norm_num at h49
  rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hcard with h | h
  · have : Subsingleton P := (Nat.card_eq_one_iff_unique.mp h).1
    exact ⟨1, fun _ _ _ => Subsingleton.elim _ _⟩
  · have e : Multiplicative F ≃* P := by
      have e' := zmodCyclicMulEquiv (isCyclic_of_prime_card h)
      rw [h] at e'
      exact e'
    exact ⟨e.symm.toMonoidHom, e.symm.injective⟩

/-- A central kernel and a small Sylow subgroup suffice for the transfer.
The last hypothesis prevents a surviving nonzero character on the image. -/
private theorem liftTransfer {D L : Type*} [Group D] [Group L] [Finite L]
    (f : D →* L) (hs : Function.Surjective f) (hc : f.ker ≤ center D)
    (hL : Nat.card L ∣ 672)
    (kill : ∀ ξ : D →* Multiplicative F, (∀ d, f d = 1 → ξ d = 1) → ∀ d, ξ d = 1) :
    ∃ (T : D →* D) (m : ℕ), ¬ 7 ∣ m ∧ (∀ d, f (T d) = 1) ∧
      ∀ d, f d = 1 → T d = d ^ m := by
  let P : Sylow 7 L := default
  obtain ⟨e, he⟩ := embedSylow hL P
  let U : Subgroup L := P
  let E := U.comap f
  let q : E →* U := (f.comp E.subtype).codRestrict U (fun x => x.property)
  have hq : ∀ x : E, q x = 1 ↔ f x.val = 1 := fun _ => Subtype.ext_iff
  have hqcent : q.ker ≤ center E := by
    intro x hx
    apply mem_center_iff.mpr
    intro y
    exact Subtype.ext (mem_center_iff.mp (hc ((hq x).mp hx)) y.val)
  have : IsCyclic U := isCyclic_of_injective e he
  let _ : CommGroup E := commGroupOfCyclicCenterQuotient q hqcent
  let τ : D →* E := MonoidHom.transfer (MonoidHom.id E)
  have hp : ∀ d, f d = 1 → (τ d).val = d ^ E.index := by
    intro d hd
    have key : ∀ (k : ℕ) (g : D), g⁻¹ * d ^ k * g ∈ E → g⁻¹ * d ^ k * g = d ^ k := by
      intro k g _
      have hk : d ^ k ∈ center D := (center D).pow_mem (hc hd) k
      rw [mem_center_iff.mp hk g⁻¹, mul_assoc, inv_mul_cancel, mul_one]
    unfold τ
    rw [MonoidHom.transfer_eq_pow _ d key]
    rfl
  refine ⟨E.subtype.comp τ, E.index, ?_, ?_, hp⟩
  · change ¬ 7 ∣ (U.comap f).index
    rw [U.index_comap_of_surjective hs]
    exact P.not_dvd_index
  · let ξ : D →* Multiplicative F := e.comp (q.comp τ)
    have hz : ∀ d, f d = 1 → ξ d = 1 := by
      intro d hd
      have hqd : q (τ d) = 1 := (hq _).mpr (by rw [hp d hd, map_pow, hd, one_pow])
      exact (congrArg e hqd).trans (map_one e)
    intro d
    apply (hq (τ d)).mp
    apply he
    exact (kill ξ hz d).trans (map_one e).symm

universe u

theorem transfer_center (H : Type u) [Group H] (p : H →* A)
    (hp : ∀ h, p h = 1 ↔ h ∈ Subgroup.center H)
    (hB : Nat.card B = 672)
    (kill : ∀ ξ : compD p →* Multiplicative F,
      (∀ d, p d.val = 1 → ξ d = 1) → ∀ d, ξ d = 1) :
    ∃ (T : compD p →* Subgroup.center H) (m : ℕ), ¬ 7 ∣ m ∧
      ∀ (d : compD p), p d.val = 1 → (T d).val = d.val ^ m := by
  have : Finite B := Nat.finite_of_card_ne_zero (by rw [hB]; decide)
  let r : compD p →* B :=
    { toFun := fun d => (p d.val).b
      map_one' := by simp
      map_mul' := by simp }
  let f := r.rangeRestrict
  have hf : ∀ d : compD p, f d = 1 ↔ p d.val = 1 := by
    intro d
    constructor
    · intro hd
      exact A.ext d.property (congrArg Subtype.val hd)
    · intro hd
      apply Subtype.ext
      change (p d.val).b = 1
      rw [hd, A.one_b]
  have hc : f.ker ≤ center (compD p) := by
    intro d hd
    apply mem_center_iff.mpr
    intro x
    exact Subtype.ext (mem_center_iff.mp ((hp d.val).mp ((hf d).mp hd)) x.val)
  have hL : Nat.card r.range ∣ 672 := hB ▸ r.range.card_subgroup_dvd_card
  obtain ⟨T, m, hm, hT, hz⟩ := liftTransfer f r.rangeRestrict_surjective hc hL
    (fun ξ h => kill ξ fun d hd => h d ((hf d).mpr hd))
  have hmem : ∀ d, (T d).val ∈ center H := fun d => (hp _).mp ((hf _).mp (hT d))
  refine ⟨((compD p).subtype.comp T).codRestrict (center H) hmem, m, hm, ?_⟩
  intro d hd
  exact congrArg Subtype.val (hz d ((hf d).mpr hd))

end K629
