import Kourovka1489.PrefixFusion
import Kourovka1489.HallArithmetic

/-!
# Parity of a central step of width two

Refine a central kernel of order `p^2` by a subgroup of order `p`. The upper
step has strictly more classes than the minimum for a kernel of order `p`.
If Hall's abundance is unchanged at the two endpoints, the middle abundance
agrees with both and the larger group must have even order exponent.
-/

namespace Kourovka1489.Parity

universe u

variable {Q : Type u} [Group Q] [Finite Q] {p m a : ℕ}

/-- The class-count increment is strict if the center properly contains the
nontrivial central kernel. -/
theorem strict_class_step (C : Subgroup Q) [C.Normal] (hc : C ≤ Subgroup.center Q)
    (hp : p.Prime) (hcsize : Nat.card C = p) (hz : p < Nat.card (Subgroup.center Q)) :
    Nat.card (ConjClasses (Q ⧸ C)) + p < Nat.card (ConjClasses Q) + 1 := by
  have hle := Fusion.class_count_ge C hc
  rw [hcsize] at hle
  by_contra! h
  have he : Nat.card (ConjClasses Q) =
      Nat.card (ConjClasses (Q ⧸ C)) + Nat.card C - 1 := by omega
  have hn : 1 < Nat.card C := hcsize.symm ▸ hp.one_lt
  rw [Fusion.center_eq_of_eq C hc hn he, hcsize] at hz
  exact Nat.lt_irrefl _ hz

/-- In the situation of the strict inequality, at least two classes split. -/
theorem two_le_splitCount (C : Subgroup Q) [C.Normal] (hc : C ≤ Subgroup.center Q)
    (hp : p.Prime) (hcsize : Nat.card C = p) (hz : p < Nat.card (Subgroup.center Q)) :
    2 ≤ Fusion.splitCount C p := by
  have h := strict_class_step C hc hp hcsize hz
  rw [Fusion.class_count_prime C hc hp hcsize] at h
  by_contra! hlt
  have hle := Nat.mul_le_mul_left (p-1) (show Fusion.splitCount C p ≤ 1 by omega)
  rw [mul_one] at hle
  have := hp.two_le
  omega

/-- An order-`p` central refinement of a given central subgroup of order `p^2`,
with the order of the intermediate quotient. -/
theorem exists_central_refinement (Z : Subgroup Q) (hz : Z ≤ Subgroup.center Q)
    (hp : p.Prime) (hzsize : Nat.card Z = p^2) (hQ : Nat.card Q = p^(m+2)) :
    ∃ C : Subgroup Q, C ≤ Z ∧ C.Normal ∧ Nat.card C = p ∧ Nat.card (Q ⧸ C) = p^(m+1) := by
  have hd : p^1 ∣ Nat.card Z := by rw [hzsize]; exact pow_dvd_pow p (by decide)
  obtain ⟨C, hcsize, hle⟩ := Sylow.exists_subgroup_card_pow_prime_le hp Z hd
  rw [pow_one] at hcsize
  refine ⟨C, hle, Subgroup.normal_of_le_center (hle.trans hz), hcsize, ?_⟩
  have h := C.card_eq_card_quotient_mul_card_subgroup
  rw [hcsize, hQ, pow_succ p (m+1)] at h
  exact Nat.eq_of_mul_eq_mul_right hp.pos h.symm

/-- The lower step of the refinement has central kernel `Z/C` of order `p`. -/
theorem lower_refinement_step (Z C : Subgroup Q) [Z.Normal] [C.Normal]
    (hz : Z ≤ Subgroup.center Q) (hle : C ≤ Z)
    (hp : p.Prime) (hzsize : Nat.card Z = p^2) (hcsize : Nat.card C = p) :
    Nat.card (ConjClasses (Q ⧸ Z)) + p ≤ Nat.card (ConjClasses (Q ⧸ C)) + 1 := by
  let f := QuotientGroup.mk' C
  have hc : Z.map f ≤ Subgroup.center (Q ⧸ C) :=
    (Subgroup.map_mono hz).trans
      (Subgroup.map_center_le_center (QuotientGroup.mk'_surjective C))
  have hs : Nat.card (Z.map f) = p := by
    unfold f
    rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk']
    have h := Subgroup.relIndex_mul_card C Z
    rw [inf_eq_left.mpr hle, hcsize, hzsize, pow_two] at h
    exact Nat.eq_of_mul_eq_mul_right hp.pos h
  have h := Fusion.class_count_ge (Z.map f) hc
  rw [hs] at h
  let e := QuotientGroup.quotientQuotientEquivQuotient C Z hle
  have hl : Nat.card (ConjClasses (Q ⧸ Z)) ≤
      Nat.card (ConjClasses ((Q ⧸ C) ⧸ Z.map f)) :=
    Nat.card_le_card_of_surjective (ConjClasses.map e.toMonoidHom)
      (ConjClasses.map_surjective e.surjective)
  omega

/-- The only Hall input beyond the two endpoints is existence of a Hall count
for intermediate quotients. No monotonicity is assumed. -/
theorem free_double_even (Z : Subgroup Q) [Z.Normal] (hz : Z ≤ Subgroup.center Q)
    (hp : p.Prime) (hzsize : Nat.card Z = p^2) (hQ : Nat.card Q = p^(m+2))
    (hbelow : Nat.card (ConjClasses (Q ⧸ Z)) = Hall.count p m a)
    (habove : Nat.card (ConjClasses Q) = Hall.count p (m+2) a)
    (hmiddle : ∀ (C : Subgroup Q) [C.Normal], C ≤ Z → Nat.card C = p →
      Nat.card (Q ⧸ C) = p^(m+1) →
      ∃ b, Nat.card (ConjClasses (Q ⧸ C)) = Hall.count p (m+1) b) :
    (m+2) % 2 = 0 := by
  obtain ⟨C, hle, hnormal, hcsize, hquot⟩ := exists_central_refinement Z hz hp hzsize hQ
  obtain ⟨b, hb⟩ := hmiddle C hle hcsize hquot
  have hbig : p < Nat.card (Subgroup.center Q) := by
    apply lt_of_lt_of_le _ (Subgroup.card_le_of_le hz)
    rw [hzsize]
    exact lt_self_pow₀ hp.one_lt (by decide)
  have hlo := lower_refinement_step Z C hz hle hp hzsize hcsize
  have hhi := strict_class_step C (hle.trans hz) hp hcsize hbig
  rw [hbelow, hb] at hlo
  rw [habove, hb] at hhi
  have hab : a ≤ b := Hall.monotone (m := m) (d := 1) hp.two_le (by rwa [pow_one])
  have hba : b ≤ a := Hall.monotone (m := m+1) (d := 1) hp.two_le (by
    rw [pow_one]
    exact hhi.le)
  have heq := Nat.le_antisymm hba hab
  subst b
  have := Hall.free_double_even hp.two_le hhi
  omega

/-- Apply the parity criterion to the actual lower central quotients. -/
theorem prefix_free_double_even (hp : p.Prime) (hQ : IsPGroup p Q) {i : ℕ}
    (hwidth : width Q p i = 2)
    (hsize : Nat.card («prefix» Q (i+1)) = p^(m+2))
    (hbelow : Nat.card (ConjClasses («prefix» Q i)) = Hall.count p m a)
    (habove : Nat.card (ConjClasses («prefix» Q (i+1))) = Hall.count p (m+2) a)
    (hmiddle : ∀ (C : Subgroup («prefix» Q (i+1))) [C.Normal], C ≤ layer Q i →
      Nat.card C = p → Nat.card («prefix» Q (i+1) ⧸ C) = p^(m+1) →
      ∃ b, Nat.card (ConjClasses («prefix» Q (i+1) ⧸ C)) = Hall.count p (m+1) b) :
    (m+2) % 2 = 0 := by
  refine free_double_even (layer Q i) (layer_central Q i) hp ?_ hsize ?_ habove hmiddle
  · rw [layer_card Q hp hQ i, hwidth]
  · rwa [prefix_quot_class_count Q i]

end Kourovka1489.Parity
