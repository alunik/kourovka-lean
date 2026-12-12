import Kourovka1489.Series

/-! The image of an actual lower central term at the next quotient is central.
Its cardinality is the prime raised to the corresponding width. -/
namespace Kourovka1489

universe u

variable (G : Type u) [Group G]

abbrev «prefix» (i : ℕ) := G ⧸ gamma G i
abbrev layer (i : ℕ) : Subgroup («prefix» G (i+1)) :=
  (gamma G i).map (QuotientGroup.mk' (gamma G (i+1)))

theorem layer_central (i : ℕ) : layer G i ≤ Subgroup.center («prefix» G (i+1)) := by
  let f := QuotientGroup.mk' (gamma G (i+1))
  have ht : (⊤ : Subgroup G).map f = ⊤ := by
    rw [Subgroup.map_top, MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)]
  rw [← Subgroup.commutator_top_right_eq_bot_iff_le_center]
  change ⁅(gamma G i).map f, ⊤⁆ = ⊥
  rw [← ht, ← Subgroup.map_commutator]
  change (gamma G (i+1)).map f = ⊥
  rw [Subgroup.map_eq_bot_iff]
  unfold f
  rw [QuotientGroup.ker_mk']

variable [Finite G] {p m : ℕ}

theorem layer_card (hp : p.Prime) (hG : IsPGroup p G) (i : ℕ) :
    Nat.card (layer G i) = p ^ width G p i := by
  have hle : gamma G (i+1) ≤ gamma G i := Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ i)
  unfold layer
  rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk']
  have eq := Subgroup.relIndex_mul_card (gamma G (i+1)) (gamma G i)
  rw [inf_eq_left.mpr hle, factor_card G hp hG i] at eq
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos eq

theorem central_card_le_classes (H : Subgroup G) (hc : H ≤ Subgroup.center G) :
    Nat.card H ≤ Nat.card (ConjClasses G) := by
  apply Nat.card_le_card_of_injective (fun x : H => ConjClasses.mk (x : G))
  intro x y he
  apply Subtype.ext
  obtain ⟨a,ha⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he)
  rwa [Subgroup.mem_center_iff.mp (hc x.property) a, mul_inv_cancel_right] at ha

theorem prefix_class_le (i : ℕ) :
    Nat.card (ConjClasses («prefix» G i)) ≤ Nat.card (ConjClasses G) :=
  Nat.card_le_card_of_surjective _ (ConjClasses.map_surjective (QuotientGroup.mk'_surjective _))

theorem width_class_bound (hp : p.Prime) (hG : IsPGroup p G) (i : ℕ) :
    p ^ width G p i ≤ Nat.card (ConjClasses G) := by
  rw [← layer_card G hp hG i]
  exact (central_card_le_classes _ (layer G i) (layer_central G i)).trans (prefix_class_le G _)

theorem width_le_of_classes_lt_pow (hp : p.Prime) (hG : IsPGroup p G) {b : ℕ}
    (hb : Nat.card (ConjClasses G) < p ^ (b+1)) (i : ℕ) :
    width G p i ≤ b := by
  have h := (width_class_bound G hp hG i).trans_lt hb
  exact Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ hp.one_lt).mp h)

end Kourovka1489
