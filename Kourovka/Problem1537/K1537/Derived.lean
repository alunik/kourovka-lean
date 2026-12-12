import K1537.MaxCent

open Subgroup
namespace K1537
variable {G : Type*} [Group G]

/-- Derived series computed in the original group. -/
def der (H : Subgroup G) : ℕ → Subgroup G
  | 0 => H
  | n + 1 => ⁅der H n, der H n⁆

lemma der_mono {A B : Subgroup G} (h : A ≤ B) (n : ℕ) : der A n ≤ der B n := by
  induction n with
  | zero => exact h
  | succ n ih => exact commutator_mono ih ih

lemma der_map (H : Subgroup G) (n : ℕ) :
    (Subgroup.derivedSeries H n).map H.subtype = der H n := by
  induction n with
  | zero => rw [Subgroup.derivedSeries_zero, Subgroup.map_top, range_subtype, der]
  | succ n ih => rw [Subgroup.derivedSeries_succ, map_commutator, ih, der]

lemma der_sub (H : Subgroup G) (n : ℕ) :
    (der H n).subgroupOf H = Subgroup.derivedSeries H n := by
  rw [← der_map, subgroupOf, comap_map_eq_self_of_injective H.subtype_injective]

lemma der_le (H : Subgroup G) (n : ℕ) : der H n ≤ H := by
  rw [← der_map]
  exact map_subtype_le _

lemma der_anti (H : Subgroup G) (d : ℕ) : der H (d+1) ≤ der H d := by
  rw [← der_map, ← der_map]
  exact map_mono (Subgroup.derivedSeries_antitone H (Nat.le_succ d))

lemma der_norm (H : Subgroup G) (d : ℕ) : H ≤ normalizer (der H d : Set G) := by
  rw [← normal_subgroupOf_iff_le_normalizer (der_le H d), der_sub]
  exact Subgroup.derivedSeries_normal H d

lemma nonsol_der {H : Subgroup G} (hn : ¬ Group.IsSolvable H) (d : ℕ) :
    ¬ der H d ≤ cent (der H d) := by
  intro h
  apply hn
  refine ⟨⟨d+1, ?_⟩⟩
  rw [← map_subtype_inj, Subgroup.map_bot, der_map, der]
  exact commutator_eq_bot_iff_le_centralizer.mpr h

end K1537
