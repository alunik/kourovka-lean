import Kourovka1490.Single
import Kourovka1489.PolynomialOrder

/-!
Only non-initial wide lower central factors at large primes can obstruct
a uniform bound. No hypothesis on the earlier factors is made here.
-/
namespace Kourovka1490

open Kourovka1489
universe u

def LargePrimeWide : Prop :=
  ∀ a : ℕ, ∃ b p₀ : ℕ, ∀ (p n e : ℕ), p.Prime → p₀ ≤ p → e ≤ 1 →
    ∀ (G : Type u) [Group G] [Finite G], Nat.card G = p ^ (2*n+e) →
      Nat.card (ConjClasses G) = HallCount p n e a →
      ∀ i : ℕ, 1 ≤ i → b ≤ i → i+1 < Group.nilpotencyClass G →
        2 ≤ width G p i → Detect G i

theorem bound_iff_wide : BoundedRadicals.{u} ↔ LargePrimeWide.{u} := by
  constructor
  · intro h a
    obtain ⟨b,hb⟩ := h a
    exact ⟨b,0,fun p n e hp _ he G _ _ hg hk i _ hi hc _ => hb p n e hp he G hg hk i hi hc⟩
  intro h a
  obtain ⟨b,p₀,hb⟩ := h a
  obtain ⟨M,hM⟩ := polynomial_order.{u} a
  refine ⟨max (b+1) (M*p₀^6), ?_⟩
  intro p n e hp he G _ _ hg hk i hi hc
  have hpG : IsPGroup p G := IsPGroup.of_card hg
  have hpos := width_pos G hp hpG (show i < Group.nilpotencyClass G by omega)
  by_cases hw : width G p i = 1
  · exact detect_single hp hpG hc hw
  have ht : p₀ ≤ p := by
    by_contra! hsmall
    have hb' := (hM p n e hp he G hg hk).trans
      (Nat.mul_le_mul_left M (Nat.pow_le_pow_left hsmall.le 6))
    have hclass := coclass_sum G hp hg
    omega
  exact hb p n e hp ht he G hg hk i (by omega) (by omega) hc (by omega)

theorem wide_reduction : UniformCoincidence.{u} ↔ LargePrimeWide.{u} :=
  exact_reduction.trans bound_iff_wide

/-- A concrete bound if all lower central factors from b onwards are single.
The threshold is uniform over primes. -/
theorem single_tail {G : Type u} [Group G] [Finite G] {p n e a b : ℕ}
    (hp : p.Prime) (he : e ≤ 1) (hm : Nat.card G = p ^ (2*n+e))
    (hk : Nat.card (ConjClasses G) = HallCount p n e a)
    (h : ∀ d : ℕ, b ≤ d → d+1 < Group.nilpotencyClass G → width G p d = 1)
    (i : ℕ) (hi : b+2*a+3 ≤ i) (hi' : i ≤ Group.nilpotencyClass G + 1) :
    gamma G (i-1) = Subgroup.upperCentralSeries G (Group.nilpotencyClass G + 1 - i) := by
  let : Fact p.Prime := ⟨hp⟩
  have hg : IsPGroup p G := IsPGroup.of_card hm
  let : Group.IsNilpotent G := hg.isNilpotent
  obtain ⟨g,hg'⟩ := profile_exists G hall_law hp hg
  have ha : g (Group.nilpotencyClass G) = a := profile_last G hp hm hg'
    (by rw [Hall.count_eq he]; exact hk)
  obtain ⟨s,hs,hs',hsz⟩ := exact_near hp hg hg' a b ha (by omega)
  exact coincidence_from hsz (fun d hd hc =>
    detect_single hp hg hc (h d (hs.trans hd) hc)) i (by omega) hi'

#print axioms wide_reduction
#print axioms single_tail
end Kourovka1490
