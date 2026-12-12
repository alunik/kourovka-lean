import Kourovka1489.DoubleCriterion
import Kourovka1489.JZSection
import Kourovka1489.JZCount

/-!
# The early quotient forced by a run of free doubles

For the zero-based lower central series, `gamma G i` denotes the term
of degree i+1. Once the levels are twice the degrees, elements at depth
i centralize the term at depth L-i-1 in the quotient of class at most L.
They also centralize themselves and lie outside that term. This gives an
extra factor of p in the contribution of each selected layer.
-/

namespace Kourovka1489.RunCount

open Finset

universe u

variable (G : Type u) [Group G] [Finite G] {p a i L : ℕ} {f : ℕ → ℕ}

/-- At most one unit above twice the degree is possible. As long as it
persists, every step starting at a positive index increases abundance. -/
theorem level_bound (hp : p.Prime) (hG : IsPGroup p G) (hf : Profile G p f)
    (hclass : L ≤ Group.nilpotencyClass G)
    (hfirst : width G p 0 ≤ 3)
    (hrest : ∀ i, 1 ≤ i → i < L → width G p i ≤ 2)
    (s : ℕ) (hs : 1 ≤ s) (hsL : s ≤ L) :
    level G p s ≤ 2*s+1 ∧ (level G p s = 2*s+1 → s ≤ f s + 1) := by
  induction s, hs using Nat.le_induction with
  | base =>
    have hzero : level G p 0 = 0 := Nat.sub_self _
    have hstep : level G p 1 = level G p 0 + width G p 0 := level_succ G p 0
    omega
  | succ i hi ih =>
    obtain ⟨hu, ha⟩ := ih (by omega)
    have hw := hrest i hi (by omega)
    have he := level_succ G p i
    refine ⟨by omega, ?_⟩
    intro htop
    have hodd : level G p i = 2*i+1 := by omega
    have hprev := ha hodd
    have hmono : f i ≤ f (i+1) := profile_mono G hp hG hf (Nat.le_succ i)
    by_contra! hbad
    have hfix : i ∈ doublesAt G p f (f i) := by
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩,
        rfl, by omega, by omega⟩
    have := even_at_double G hp hG hf hfix
    omega

theorem level_exact (hp : p.Prime) (hG : IsPGroup p G) (hf : Profile G p f)
    (hend : f (Group.nilpotencyClass G) = a) (hclass : L ≤ Group.nilpotencyClass G)
    (hlo : ∀ s, 1 ≤ s → s ≤ L → 2*s ≤ level G p s)
    (hfirst : width G p 0 ≤ 3)
    (hrest : ∀ i, 1 ≤ i → i < L → width G p i ≤ 2)
    (s : ℕ) (hs : a+2 ≤ s) (hsL : s ≤ L) : level G p s = 2*s := by
  obtain ⟨hu, ha⟩ := level_bound G hp hG hf hclass hfirst hrest s (by omega) hsL
  have hf' := profile_mono G hp hG hf (hsL.trans hclass)
  have := hlo s (by omega) hsL
  omega

/-- The size of each lower central term in a prefix, without a width
hypothesis. -/
theorem prefix_gamma_card (hp : p.Prime) (hG : IsPGroup p G) (hi : i ≤ L) :
    Nat.card (gamma («prefix» G L) i) = p^(level G p L - level G p i) := by
  have hle : gamma G L ≤ gamma G i := Subgroup.lowerCentralSeries_antitone _ hi
  have h := Subgroup.relIndex_mul_card (gamma G L) (gamma G i)
  rw [inf_eq_left.mpr hle, gamma_card G hp hG L, gamma_card G hp hG i] at h
  unfold «prefix»
  rw [← JZSection.quotient_gamma, ← JZSection.relIndex_eq_card_map]
  apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos (weight G p L))
  rw [h, ← pow_add]
  congr 1
  unfold level
  have := weight_anti G p hi
  have := weight_anti G p (Nat.zero_le i)
  omega

omit [Finite G] in
theorem prefix_gamma_bot (L : ℕ) : gamma («prefix» G L) L = ⊥ := by
  unfold «prefix»
  rw [← JZSection.quotient_gamma, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']


private noncomputable def term (i : ℕ) : Finset G :=
  (Set.toFinite (gamma G i : Set G)).toFinset

private theorem mem_term {x : G} : x ∈ term G i ↔ x ∈ gamma G i :=
  Set.Finite.mem_toFinset _

private theorem term_card (i : ℕ) : (term G i).card = Nat.card (gamma G i) := by
  unfold term
  rw [← Set.ncard_eq_toFinset_card, ← Nat.card_coe_set_eq]
  rfl

private theorem term_anti (i : ℕ) : term G (i+1) ⊆ term G i := by
  intro x hx
  exact (mem_term G).mpr (Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ i)
    ((mem_term G).mp hx))

/-- The tail centralizes each element of the selected layer. The element
itself forces strict containment, giving another factor of p. -/
theorem centralizer_lower (hp : p.Prime) (hG : IsPGroup p G)
    (hbot : gamma G L = ⊥) (hi : 2*(i+1) ≤ L)
    {x : G} (hx : x ∈ gamma G i) (hx' : x ∉ gamma G (i+1)) :
    Nat.card (gamma G (L-(i+1))) * p ≤ Nat.card (Subgroup.centralizer {x}) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := hG.isNilpotent
  have hc : Group.nilpotencyClass G ≤ L :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp hbot
  apply Power.subgroup_step hp hG
  refine ⟨Power.deep_centralizes (by omega) hx, ?_⟩
  intro hle
  have ht : gamma G (L-(i+1)) ≤ gamma G (i+1) :=
    Subgroup.lowerCentralSeries_antitone _ (by omega)
  exact hx' (ht (hle (Subgroup.mem_centralizer_singleton_iff.mpr rfl)))

private noncomputable def csize (x : G) := Nat.card (Subgroup.centralizer {x})

/-- Contribution of a single layer to the sum of centralizer orders. -/
private theorem layer_sum [DecidableEq G] (hp : p.Prime) (hG : IsPGroup p G)
    (hbot : gamma G L = ⊥) (hi : 2*(i+1) ≤ L)
    (hstep : Nat.card (gamma G i) = p^2 * Nat.card (gamma G (i+1)))
    (htail : Nat.card (gamma G (i+1)) * Nat.card (gamma G (L-(i+1))) = Nat.card G) :
    p * (p^2-1) * Nat.card G ≤ ∑ x ∈ term G i \ term G (i+1), csize G x := by
  have hcard : (term G i \ term G (i+1)).card = (p^2-1)*Nat.card (gamma G (i+1)) := by
    rw [card_sdiff_of_subset (term_anti G i), term_card, term_card, hstep, Nat.sub_mul, one_mul]
  calc
    _ = (term G i \ term G (i+1)).card * (Nat.card (gamma G (L-(i+1))) * p) := by
      rw [hcard, ← htail]
      ring
    _ = ∑ _x ∈ term G i \ term G (i+1), Nat.card (gamma G (L-(i+1))) * p := by
      rw [sum_const, smul_eq_mul]
    _ ≤ _ := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨hx, hx'⟩ := mem_sdiff.mp hx
      exact centralizer_lower G hp hG hbot hi ((mem_term G).mp hx)
        (fun h => hx' ((mem_term G).mpr h))


/-- Summing over disjoint layers from index a+2 to 3a+6 yields the
class-count lower bound for a group with the specified tail orders. -/
theorem count_lower (hp : p.Prime) (hG : IsPGroup p G)
    (hL : L = 6*a+16) (hbot : gamma G L = ⊥)
    (horder : Nat.card G = p^(2*L))
    (ht : ∀ i, a+2 ≤ i → i ≤ L → Nat.card (gamma G i) = p^(2*L-2*i)) :
    (2*a+5)*p*(p^2-1) ≤ Nat.card (ConjClasses G) := by
  classical
  let := Fintype.ofFinite G
  have hsum (n : ℕ) (hn : a+2 ≤ n) (hun : n ≤ 3*a+7) :
      (n-(a+2))*(p*(p^2-1)*Nat.card G) + (∑ x ∈ term G n, csize G x) ≤
        ∑ x ∈ term G (a+2), csize G x := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hstep : Nat.card (gamma G n) = p^2 * Nat.card (gamma G (n+1)) := by
        rw [ht n hn (by omega), ht (n+1) (by omega) (by omega), ← pow_add]
        congr 1
        omega
      have htail : Nat.card (gamma G (n+1)) * Nat.card (gamma G (L-(n+1))) =
          Nat.card G := by
        rw [ht (n+1) (by omega) (by omega), ht (L-(n+1)) (by omega) (by omega),
          ← pow_add, horder]
        congr 1
        omega
      have h := layer_sum G hp hG hbot (by omega) hstep htail
      rw [show n+1-(a+2) = n-(a+2)+1 by omega, add_mul, one_mul, add_assoc]
      refine le_trans (Nat.add_le_add_left ?_ _) (ih (by omega))
      rw [← sum_sdiff (term_anti G n)]
      exact Nat.add_le_add_right h _
  have hb : (∑ x ∈ term G (a+2), csize G x) ≤ Nat.card (ConjClasses G) * Nat.card G := by
    rw [← JZCount.centralizer_sum G]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have h := (hsum (3*a+7) (by omega) le_rfl).trans hb
  rw [show 3*a+7-(a+2) = 2*a+5 by omega, ← mul_assoc, ← mul_assoc (2*a+5)] at h
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := G))
  exact (Nat.le_add_right _ _).trans h

/-- The lower bound exceeds Hall's count at exponent 2L and abundance at
most a, already for p greater than L. -/
theorem count_lt {b : ℕ} (hp : p.Prime) (hL : L = 6*a+16) (hlarge : L < p)
    (hb : b ≤ a) : Hall.count p (2*L) b < (2*a+5)*p*(p^2-1) := by
  have hsmall := Nat.mul_le_mul hb (Nat.sub_le p 1)
  have hmul := Nat.mul_le_mul_right p (show a+1 ≤ 2*a+5 by omega)
  rw [add_mul a 1, one_mul] at hmul
  have hbound : L + b*(p-1) + 1 ≤ (2*a+5)*p := by omega
  have h := Nat.mul_le_mul_right (p^2-1) hbound
  rw [add_mul, add_mul, one_mul, mul_right_comm b (p-1)] at h
  unfold Hall.count HallCount
  rw [show 2*L / 2 = L by omega, show 2*L % 2 = 0 by omega, pow_zero]
  have := Nat.pow_le_pow_left hp.two_le 2
  omega


/-- The simultaneous lower level bounds and upper width bounds forced
by a long run of free doubles are impossible. -/
theorem impossible (hp : p.Prime) (hG : IsPGroup p G) (hf : Profile G p f)
    (hend : f (Group.nilpotencyClass G) = a)
    (hL : L = 6*a+16) (hlarge : L < p) (hclass : L ≤ Group.nilpotencyClass G)
    (hlo : ∀ s, 1 ≤ s → s ≤ L → 2*s ≤ level G p s)
    (hfirst : width G p 0 ≤ 3)
    (hrest : ∀ i, 1 ≤ i → i < L → width G p i ≤ 2) : False := by
  have ht := level_exact G hp hG hf hend hclass hlo hfirst hrest
  have hlev := ht L (by omega) le_rfl
  have horder : Nat.card («prefix» G L) = p^(2*L) := by
    rw [prefix_card G hp hG L, hlev]
  have htail (i : ℕ) (hi : a+2 ≤ i) (hiL : i ≤ L) :
      Nat.card (gamma («prefix» G L) i) = p^(2*L-2*i) := by
    rw [prefix_gamma_card G hp hG hiL, hlev, ht i hi hiL]
  have h := count_lower («prefix» G L) hp (hG.to_quotient (gamma G L)) hL
    (prefix_gamma_bot G L) horder htail
  rw [hf L, hlev] at h
  exact (count_lt hp hL hlarge ((profile_mono G hp hG hf hclass).trans_eq hend)).not_ge h

end Kourovka1489.RunCount
