import K2148.Quasi
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The lower-bound direction of Bavard duality and its application to the quotient. -/

namespace K2148

variable {E : Type} [Group E]

/-- A normalized homogeneous quasimorphism on the quotient, pulled back to E. -/
def Charge (N : Subgroup E) (z : E) (D : ℝ) : Prop :=
  ∃ q : E → ℝ, HQ q D ∧ q z = 1 ∧ ∀ x y, x⁻¹ * y ∈ N → q x = q y

/-- Every commutator expression for a power in the quotient obeys the genus estimate. -/
def Estimate (N : Subgroup E) (z : E) (D : ℝ) : Prop :=
  ∀ (r : ℤ) (L : List (E × E)), (handles L)⁻¹ * z ^ r ∈ N →
    |(r : ℝ)| ≤ 2 * (L.length : ℝ) * D

/-- Some positive power belongs to the commutator subgroup of the quotient. -/
def DerivedPower (N : Subgroup E) (z : E) : Prop :=
  ∃ s : ℕ, 0 < s ∧ ∃ L : List (E × E), (handles L)⁻¹ * z ^ s ∈ N

/-- Supremum direction of Bavard duality, stated without infima or suprema.
For x in the derived group, B is a lower bound on cl(x^n)/n for all positive n.
For each positive A strictly below B, a homogeneous quasimorphism has ratio
q(x)/(2d) above A, where d is a positive defect bound. Its sign is chosen
so that q(x) is positive. No attainment of the supremum is assumed. -/
def Bavard : Prop :=
  ∀ (G : Type) [Group G] (x : G), (∃ L : List (G × G), handles L = x) →
    ∀ A B : ℝ, 0 < A → A < B →
      (∀ (n : ℕ), 0 < n → ∀ L : List (G × G), handles L = x ^ n →
        B * (n : ℝ) ≤ (L.length : ℝ)) →
      ∃ (q : G → ℝ) (d : ℝ), HQ q d ∧ 0 < d ∧ A < q x / (2 * d)

private theorem handles_image {G : Type} [Group G] (p : E →* G) (L : List (E × E)) :
    p (handles L) = handles (L.map fun t => (p t.1, p t.2)) := by
  simp only [handles, map_list_prod, List.map_map, Function.comp_def, map_mul, map_inv]

/-- Lift both entries of each commutator without changing the number of handles. -/
private theorem handles_lift {G : Type} [Group G] (p : E →* G) (hp : Function.Surjective p)
    (L : List (G × G)) :
    ∃ M : List (E × E), M.length = L.length ∧ p (handles M) = handles L := by
  refine ⟨L.map fun t => (Function.surjInv hp t.1, Function.surjInv hp t.2),
    List.length_map _, ?_⟩
  simp [handles_image, Function.comp_def, Function.surjInv_eq]

/-- Apply duality at the positive derived power and normalize the resulting
quasimorphism at z. The strict slack D' - D avoids needing an extremizer. -/
theorem Bavard.charge (dual : Bavard) {N : Subgroup E} [N.Normal] {z : E} {D D' : ℝ}
    (hp : DerivedPower N z) (he : Estimate N z D) (hd : 0 < D) (hlt : D < D') :
    Charge N z D' := by
  obtain ⟨s, hs, L, hL⟩ := hp
  let p := QuotientGroup.mk' N
  have heq (x y : E) : p x = p y ↔ x⁻¹ * y ∈ N := QuotientGroup.eq
  have hderived : ∃ M : List ((E ⧸ N) × (E ⧸ N)), handles M = p z ^ s := by
    refine ⟨L.map fun t => (p t.1, p t.2), ?_⟩
    rw [← handles_image, ← map_pow]
    exact (heq _ _).mpr hL
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hd' := hd.trans hlt
  have hlow (n : ℕ) (_hn : 0 < n) (K : List ((E ⧸ N) × (E ⧸ N)))
      (hK : handles K = (p z ^ s) ^ n) :
      (s : ℝ) / (2 * D) * n ≤ K.length := by
    obtain ⟨M, hm, hmK⟩ := handles_lift p (QuotientGroup.mk'_surjective N) K
    have hrel : (handles M)⁻¹ * z ^ ((s * n : ℕ) : ℤ) ∈ N := by
      rw [zpow_natCast, ← heq, map_pow, pow_mul, hmK, hK]
    have hb := he _ _ hrel
    rw [Int.cast_natCast, Nat.cast_mul, abs_of_nonneg (mul_nonneg hs'.le (Nat.cast_nonneg n)),
      hm] at hb
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * D)]
    exact hb.trans_eq (by ring)
  have slack : (s : ℝ) / (2 * D') < (s : ℝ) / (2 * D) :=
    div_lt_div_of_pos_left hs' (by positivity) (mul_lt_mul_of_pos_left hlt (by positivity))
  obtain ⟨q, d, hq, hdq, hratio⟩ :=
    dual (E ⧸ N) (p z ^ s) hderived _ _ (by positivity) slack hlow
  have hpow : q (p z ^ s) = (s : ℝ) * q (p z) := by
    simpa only [zpow_natCast, Int.cast_natCast] using hq.hom (p z) (s : ℤ)
  rw [hpow, div_lt_div_iff₀ (by positivity) (by positivity)] at hratio
  have hsmall : d < D' * q (p z) := by
    apply (mul_lt_mul_iff_right₀ (by positivity : 0 < 2 * (s : ℝ))).mp
    linarith only [hratio]
  have hv : 0 < q (p z) := pos_of_mul_pos_right (hdq.trans hsmall) hd'.le
  refine ⟨fun x => q (p x) / q (p z), ⟨hd'.le, ?_, ?_⟩, div_self hv.ne', ?_⟩
  · intro x y
    rw [map_mul, ← sub_div, ← sub_div, abs_div, abs_of_pos hv, div_le_iff₀ hv]
    exact (hq.defect _ _).trans hsmall.le
  · intro x j
    rw [map_zpow, hq.hom, mul_div_assoc]
  · intro x y hxy
    exact congrArg (fun u => q u / q (p z)) ((heq x y).mpr hxy)

end K2148
