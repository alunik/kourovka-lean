import Kourovka1489.Fusion

/-!
Subgroups and quotients used to reduce the exponent of a finite p-group's
order by one in Hall's class-number induction.
-/

namespace Kourovka1489.HallSubgroups

universe u

variable {G : Type u} [Group G] [Finite G] {p m : ℕ}

/-- A normal subgroup of index p, with its cardinality ready for induction. -/
theorem exists_normal_index (hp : p.Prime) (hm : Nat.card G = p ^ (m + 1)) :
    ∃ H : Subgroup G, H.Normal ∧ H.index = p ∧ Nat.card H = p ^ m := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := (IsPGroup.of_card hm).isNilpotent
  have hd : p ∣ Nat.card G := ⟨p ^ m, hm.trans (pow_succ' p m)⟩
  obtain ⟨H, hi, hn⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card hd
  refine ⟨H, hn, hi, Nat.eq_of_mul_eq_mul_right hp.pos ?_⟩
  calc
    Nat.card H * p = Nat.card H * H.index := by rw [hi]
    _ = Nat.card G := H.card_mul_index
    _ = p ^ m * p := hm.trans (pow_succ p m)

/-- A central subgroup of order p gives a quotient of the desired order.
Counting lifts of its identity class gives the inequality for class numbers. -/
theorem exists_central_quotient (hp : p.Prime) (hm : Nat.card G = p ^ (m + 1)) :
    ∃ C : Subgroup G, ∃ _ : C.Normal, C ≤ Subgroup.center G ∧ Nat.card C = p ∧
      Nat.card (G ⧸ C) = p ^ m ∧
      Nat.card (ConjClasses (G ⧸ C)) + p ≤ Nat.card (ConjClasses G) + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent G := (IsPGroup.of_card hm).isNilpotent
  have hd : p ∣ Nat.card G := ⟨p ^ m, hm.trans (pow_succ' p m)⟩
  have hcenter : p ^ 1 ∣ Nat.card (Subgroup.center G) := by
    rw [pow_one]
    exact Group.IsNilpotent.prime_dvd_card_center hd
  obtain ⟨C, hc, hle⟩ :=
    Sylow.exists_subgroup_card_pow_prime_le hp (Subgroup.center G) hcenter
  rw [pow_one] at hc
  let hn : C.Normal := Subgroup.normal_of_le_center hle
  refine ⟨C, hn, hle, hc, Nat.eq_of_mul_eq_mul_right hp.pos ?_, ?_⟩
  · calc
      Nat.card (G ⧸ C) * p = Nat.card (G ⧸ C) * Nat.card C := by rw [hc]
      _ = Nat.card G := C.card_eq_card_quotient_mul_card_subgroup.symm
      _ = p ^ m * p := hm.trans (pow_succ p m)
  · have h := Fusion.class_count_ge C hle
    rw [hc] at h
    omega

end Kourovka1489.HallSubgroups
