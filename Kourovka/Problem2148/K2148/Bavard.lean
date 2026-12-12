import K2148.StableCost
import K2148.IntegerHB
import K2148.Duality

/-!
# The strict lower-bound direction of Bavard duality

On the abelianization of the group of sequences use handle costs at odd
powers. A prescribed linear lower bound on powers gives a consistent
additive constraint on the odd-power sequence. The integer extension
theorem realizes it by a functional. The pants identity costs exactly
one half in the limit, giving the sharp constant in duality.
-/

namespace K2148
namespace Stable
noncomputable section

variable {G : Type} [Group G] {x : G} {B : ℝ}

def Lower (x : G) (B : ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ L : List (G × G), handles L = x ^ n →
      B * (n : ℝ) ≤ (L.length : ℝ)

theorem Lower.bound_nat (h : Lower x B) {a : ℝ} (k : ℕ)
    (hc : Cost ((odd x)^k) a) : B * (k:ℝ) ≤ a := by
  by_cases hk : k = 0
  · simpa [hk] using hc.nonneg
  obtain ⟨C, hc⟩ := hc
  by_contra! hlt
  let δ := B * (k:ℝ) - a
  have hp : 0 < δ := sub_pos.mpr hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (C / δ)
  have ht := (div_lt_iff₀ hp).mp hn
  obtain ⟨L, hL, hl⟩ := hc n
  have he : handles L = x ^ ((2*n+1)*k) := by
    rw [pow_mul]
    exact hL
  have hd := h ((2*n+1)*k) (by positivity) L he
  push_cast at hd
  have : δ * (2*(n:ℝ)+1) ≤ C := by unfold δ; linarith
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem Lower.bound (h : Lower x B) (hb : 0 ≤ B) {a : ℝ} (t : ℤ)
    (hc : Cost ((odd x)^t) a) : B * (t:ℝ) ≤ a := by
  by_cases ht : 0 ≤ t
  · lift t to ℕ using ht
    rw [zpow_natCast] at hc
    rw [Int.cast_natCast]
    exact h.bound_nat t hc
  · exact (mul_nonpos_of_nonneg_of_nonpos hb (by exact_mod_cast (not_le.mp ht).le)).trans hc.nonneg

/-- The extra integer variable encodes both inequalities fixing the value at x. -/
def Constraint (x : G) (B : ℝ) (v : SeqAb G) (a : ℝ) : Prop :=
  ∃ (t : ℤ) (f : ℕ → G), π f = v + t • π (odd x) ∧ Cost f (a + B*t)

theorem constraint_zero : Constraint x B 0 0 := by
  refine ⟨0, 1, by simp [π], ?_⟩
  simpa using (Cost.one (G := G))

theorem constraint_add {v w : SeqAb G} {a b : ℝ}
    (hv : Constraint x B v a) (hw : Constraint x B w b) :
    Constraint x B (v+w) (a+b) := by
  obtain ⟨t, f, hf, hcf⟩ := hv
  obtain ⟨u, g, hg, hcg⟩ := hw
  refine ⟨t+u, f*g, ?_, ?_⟩
  · rw [pi_mul, hf, hg, add_zsmul]
    ac_rfl
  · convert hcf.mul hcg using 1
    push_cast
    ring

theorem constraint_nonneg (h : Lower x B) (hb : 0 ≤ B) {a : ℝ}
    (hc : Constraint x B 0 a) : 0 ≤ a := by
  obtain ⟨t, f, hf, hcf⟩ := hc
  have he : π f = π ((odd x)^t) := by rw [hf, zero_add, pi_zpow]
  linarith only [h.bound hb t (hcf.congr he)]

theorem constraint_rev {v : SeqAb G} {a : ℝ} (hv : Constraint x B v a) :
    ∃ b, Constraint x B (-v) b := by
  obtain ⟨t, f, hf, hcf⟩ := hv
  refine ⟨a + B*t + B*t, -t, f⁻¹, ?_, ?_⟩
  · rw [pi_inv, hf, neg_add, neg_zsmul]
  · convert hcf.inv using 1
    push_cast
    ring

theorem functional (h : Lower x B) (hb : 0 ≤ B) :
    ∃ Q : SeqAb G →+ ℝ, Q (π (odd x)) = B ∧
      ∀ {f : ℕ → G} {a : ℝ}, Cost f a → |Q (π f)| ≤ a := by
  obtain ⟨Q, hQ⟩ := integerHB (Constraint x B) constraint_zero
    constraint_add (constraint_nonneg h hb) constraint_rev
  refine ⟨Q, ?_, ?_⟩
  · have hu : Q (π (odd x)) ≤ B := by
      apply hQ
      exact ⟨-1, 1, by simp [π], by simpa using (Cost.one (G := G))⟩
    have hl : Q (-π (odd x)) ≤ -B := by
      apply hQ
      exact ⟨1, 1, by simp [π], by simpa using (Cost.one (G := G))⟩
    rw [map_neg] at hl
    linarith
  · intro f a hc
    have bound {g : ℕ → G} (hg : Cost g a) : Q (π g) ≤ a :=
      hQ ⟨0, g, by simp, by simpa using hg⟩
    have hl := bound hc.inv
    rw [pi_inv, map_neg] at hl
    exact abs_le.mpr ⟨by linarith, bound hc⟩

theorem dual (h : Lower x B) (hb : 0 ≤ B) :
    ∃ q : G → ℝ, HQ q (1/2) ∧ q x = B := by
  obtain ⟨Q, hQ, hcost⟩ := functional h hb
  refine ⟨fun y => Q (π (odd y)), ⟨by norm_num, ?_, ?_⟩, hQ⟩
  · intro a b
    have he := hcost (Cost.pants a b)
    simp only [pi_mul, pi_inv, map_add, map_neg] at he
    rw [show Q (π (odd (a*b))) - Q (π (odd a)) - Q (π (odd b)) =
        Q (π (odd (a*b))) + -Q (π (odd b)) + -Q (π (odd a)) by ring]
    exact he
  · intro a t
    rw [odd_zpow, pi_zpow, map_zsmul, zsmul_eq_mul]

end
end Stable

theorem bavard : Bavard := by
  intro G _ x _ A B hA hAB h
  obtain ⟨q, hq, hx⟩ := Stable.dual (x := x) (B := B) h (hA.trans hAB).le
  refine ⟨q, 1/2, hq, by norm_num, ?_⟩
  rw [hx]
  norm_num
  exact hAB

end K2148
