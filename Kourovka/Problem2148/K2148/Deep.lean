import K2148.Projection
import K2148.Lifts
import K2148.Reduction
import K2148.MarkedFan

/-! The remaining existence problem can be stated wholly on quotients of the free group.
There are no quasimorphisms, surface estimates or central extensions in the hypothesis. -/

namespace K2148
open scoped commutatorElement
open Classical
noncomputable section

variable {G Q : Type} [Group G] [Group Q]

def Direction (H : Subgroup G) (h : G) : Prop :=
  h ∈ H ∧ ∀ v ∈ H, Commute h v ∧ ∃ k : ℕ, 0 < k ∧ ∃ j : ℤ, v ^ k = h ^ j

theorem Direction.up {H : Subgroup G} {h : G} (hH : Direction H h)
    {p : Q →* G} {u : Q} {n : ℕ} (hp : Function.Surjective p)
    (hc : ∀ x, p x = 1 → ∀ y, Commute y x)
    (ht : ∀ x, p x = 1 → ∀ m : ℕ, 0 < m → x ^ m = 1 → x = 1)
    (hu : p u = h ^ n) (x : Q) (hx : p x ∈ H) : Commute u x := by
  obtain ⟨d,hd⟩ := hp h
  have du : Commute d u := by
    have h₁ : p ((d ^ n)⁻¹ * u) = 1 := by
      rw [map_mul, map_inv, map_pow, hd, hu, inv_mul_cancel]
    simpa only [mul_inv_cancel_left] using
      ((Commute.refl d).pow_right n).mul_right (hc _ h₁ d)
  obtain ⟨hh, m, hm, j, hj⟩ := hH.2 _ hx
  have hzero : p ⁅u,x⁆ = 1 := by
    rw [map_commutatorElement, hu, (hh.pow_left n).commutator_eq]
  have hpow : Commute u (x ^ m) := by
    have h₂ : p ((d ^ j)⁻¹ * x ^ m) = 1 := by
      rw [map_mul, map_inv, map_zpow, map_pow, hd, hj, inv_mul_cancel]
    simpa only [mul_inv_cancel_left] using
      (du.symm.zpow_right j).mul_right (hc _ h₂ u)
  apply commutatorElement_eq_one_iff_commute.mp
  apply ht _ hzero m hm
  rw [(hc _ hzero x).commutatorElement_pow_right, hpow.commutator_eq]

def PowerMarks {H : Subgroup G} {B : ℝ} (M : Marking G (G ⧸ H) B) (h : G) : Prop :=
  ∀ a : G, ∀ j : ℤ, j ≠ 0 →
    M.marks a (a * h ^ j) = [(QuotientGroup.mk a, (j : ℝ))]

def Deep (A : Subgroup Ground → Prop) (P : Subgroup Ground) [P.Normal] (x : Ground) : Prop :=
  ∃ (H : Subgroup (Ground ⧸ P)) (B : ℝ) (_ : 0 ≤ B)
    (M : Marking (Ground ⧸ P) ((Ground ⧸ P) ⧸ H) B),
    Direction H (QuotientGroup.mk' P x) ∧ PowerMarks M (QuotientGroup.mk' P x) ∧
    ∃ r : ℕ, ∀ n ≥ r, A (adjoin P (x ^ n))

def MarkedBases : Prop :=
  ∃ A : Subgroup Ground → Prop, Deep A ⊥ (proj (a₀*b₀*a₀⁻¹*b₀⁻¹)) ∧
  ∀ (P : Subgroup Ground) [P.Normal], A P →
    ∀ f : Ground →* Ground, Function.Injective ((QuotientGroup.mk' P).comp f) →
      ∃ w, w ≠ 1 ∧ Deep A P (f w)

theorem Deep.available {A : Subgroup Ground → Prop} {N : Subgroup Cover} [N.Normal]
    {x : Cover} (h : Deep A (shadow N) (proj x)) (hz : Survives N z₀) :
    Available (A ∘ shadow) N z₀ x := by
  obtain ⟨H, B, hB, M, hdir, hmarks, r, hr⟩ := h
  refine ⟨B,hB,r+1,?_⟩
  intro n hn j
  let u := x ^ n * z₀ ^ j
  have hp := baseMap_surjective N
  have ht : ∀ y, baseMap N y = 1 → ∀ m : ℕ, 0 < m → y ^ m = 1 → y = 1 := by
    intro y hy m hm hpow
    obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp (ker_baseMap_le N hy)
    rw [← zpow_natCast, ← zpow_mul, ← map_zpow] at hpow
    have he := hz _ ((QuotientGroup.eq_one_iff _).mp hpow)
    rw [(mul_eq_zero.mp he).resolve_right (Int.natCast_ne_zero_iff_pos.mpr hm), zpow_zero]
  have hc := hdir.up hp (baseMap_central N) ht (baseMap_twist N x n j)
  constructor
  · intro s L T hT hrel
    refine Marking.polygon M (QuotientGroup.mk' N) (baseMap N) (QuotientGroup.mk 1)
      (cosetLift _ hp H (QuotientGroup.mk' N u)) (QuotientGroup.mk'_surjective N)
      (fun _ => (QuotientGroup.eq_one_iff _).symm) (baseMap_mk_z₀ N)
      (cosetLift_equivariant hp hc) (cosetLift_one hp hc) ?_ hT hrel
    intro a k hk
    have hn' : (n : ℤ) ≠ 0 := Int.natCast_ne_zero_iff_pos.mpr (by omega)
    rw [map_zpow, baseMap_twist, ← zpow_natCast, ← zpow_mul,
      hmarks a _ (mul_ne_zero hn' hk), MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    simp
  · intro _
    change A (shadow (adjoin N (x^n*z₀^j)))
    rw [shadow_adjoin]
    exact hr n (by omega)

theorem MarkedBases.geometry (h : MarkedBases) : Geometry := by
  obtain ⟨A, hi, hs⟩ := h
  refine ⟨A ∘ shadow, Deep.available ?_ ?_, ?_⟩
  · simpa only [shadow_bot] using hi
  · intro r hr
    have he : z₀ ^ r = 1 := hr
    have he' := congrArg (fun x : Cover => x.2.toAdd) he
    simpa [z₀, Int.toAdd_zpow] using he'
  · intro N hN hA hz f hf
    obtain ⟨w,hw,hd⟩ := hs (shadow N) hA (proj.comp f) (projected_injective N f hf)
    exact ⟨w, hw, hd.available hz⟩

theorem of_marked_bases (h : MarkedBases) : Counterexample := of_geometry h.geometry

end
end K2148

#print axioms K2148.of_marked_bases
