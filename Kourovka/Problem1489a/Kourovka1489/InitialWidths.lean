import Kourovka1489.JZFrattini
import Kourovka1489.OrderArithmetic

/-! # Width bounds on an initial segment -/
namespace Kourovka1489
universe u
variable (G : Type u) [Group G] [Finite G] {p i j a : ℕ}

theorem width_add_one_le_three (hp : p.Prime) (hG : IsPGroup p G) (hi : 0 < i)
    (hj : i < Group.nilpotencyClass G)
    (hk : Nat.card (ConjClasses («prefix» G (i+1))) < p^4) : width G p i ≤ 2 := by
  have hQ := hG.to_quotient (gamma G (i+1))
  obtain ⟨x, -, hs⟩ := Power.exists_small hp hQ hk ⊤ 0
    (by rw [Subgroup.card_top,pow_zero,mul_one])
  let C := Subgroup.centralizer ({x} : Set («prefix» G (i+1)))
  have hlt : layer G i < C := by
    have hc : layer G i ≤ C := by
      intro y hy
      exact Subgroup.mem_centralizer_singleton_iff.mpr
        (Subgroup.mem_center_iff.mp (layer_central G i hy) x).symm
    apply lt_of_le_not_ge hc
    intro h
    have hx := layer_central G i (h (Subgroup.mem_centralizer_singleton_iff.mpr rfl))
    have ht : (⊤ : Subgroup («prefix» G (i+1))) ≤ layer G i := by
      intro z _
      exact h (Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_center_iff.mp hx z))
    have hh := Subgroup.card_le_of_le ht
    rw [Subgroup.card_top, prefix_card G hp hG, layer_card G hp hG, level_succ,
      Nat.pow_le_pow_iff_right hp.one_lt] at hh
    have h1 := weight_anti G p (show 1 ≤ i from hi)
    have h2 := width_pos G hp hG (i:=0) (by omega)
    change weight G p i ≤ weight G p 1 at h1
    change 0 < weight G p 0 - weight G p 1 at h2
    unfold level at hh
    omega
  have hbound := (Power.subgroup_step hp hQ hlt).trans hs
  rw [layer_card G hp hG, ← pow_succ, Nat.pow_le_pow_iff_right hp.one_lt] at hbound
  omega

theorem prefix_classes_mono (hp : p.Prime) (hG : IsPGroup p G) :
    Monotone (fun i => Nat.card (ConjClasses («prefix» G i))) := by
  apply monotone_nat_of_le_succ
  intro i
  have h := prefix_class_step G hp hG i
  have hpw := pow_pos hp.pos (width G p i)
  omega

theorem initial_widths (hp : p.Prime) (hG : IsPGroup p G)
    (hj : j ≤ Group.nilpotencyClass G) (hpos : 1 ≤ j)
    (hk : Nat.card (ConjClasses («prefix» G j)) < p^4) :
    width G p 0 ≤ 3 ∧ ∀ i, 1 ≤ i → i < j → width G p i ≤ 2 := by
  have h := prefix_classes_mono G hp hG
  constructor
  · have hx := (central_card_le_classes _ (layer G 0) (layer_central G 0)).trans_lt
      ((h hpos).trans_lt hk)
    rw [layer_card G hp hG, Nat.pow_lt_pow_iff_right hp.one_lt] at hx
    omega
  · intro i h₁ h₂
    exact width_add_one_le_three G hp hG h₁ (h₂.trans_le hj) ((h h₂).trans_lt hk)

theorem initial_count (hp : p.Prime) (hG : IsPGroup p G) {f : ℕ → ℕ} (hf : Profile G p f)
    (he : f (Group.nilpotencyClass G) = a) (hj : j ≤ Group.nilpotencyClass G)
    (hlarge : 2*j + 2*a + 1 < p) : Nat.card (ConjClasses («prefix» G j)) < p^4 := by
  have hs := sum_width_aux G p j
  have h1 := profile_excess G hp hG hf j
  have h2 := profile_mono G hp hG hf hj
  have hw : ∑ i ∈ Finset.range j, width G p i ≤
      ∑ i ∈ Finset.range j, (2 + (width G p i - 2)) :=
    Finset.sum_le_sum (fun i _ => by omega)
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_range] at hw
  rw [hf j]
  refine (JZ.elementary_count_upper hp _ _).trans_lt ?_
  rw [pow_succ' p 3]
  exact Nat.mul_lt_mul_of_pos_right (by unfold level; omega) (pow_pos hp.pos 3)

end Kourovka1489
