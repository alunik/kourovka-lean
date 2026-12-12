import K2085.Orbit
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Group

set_option autoImplicit false
noncomputable section
namespace K2085.Regular

open FreeGroup

variable {α G : Type} [Group G] (w : Word α) (f : FreeGroup α →* G)

def rightPerm (x : α) : Equiv.Perm G := Equiv.mulRight (f (FreeGroup.of x))

theorem act_regular (u : G) (a : FreeGroup α) : act (rightPerm f) u a = u * f a := by
  induction a using FreeGroup.induction_on generalizing u with
  | one => simp
  | of x => rw [act_of]; rfl
  | inv_of x _ => rw [act_of_inv, _root_.map_inv]; rfl
  | mul a b ha hb => rw [act_mul, ha, hb, _root_.map_mul, mul_assoc]

abbrev Tracks := G ⧸ Subgroup.zpowers (f (mk w))

def track (s : G × Phase w) : Tracks w f :=
  QuotientGroup.mk (s.1 * (f (pre w s.2))⁻¹)

theorem track_onto (hne : w ≠ []) (a : Tracks w f) : ∃ s, track w f s = a := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  let j : Phase w := ⟨0, List.length_pos_iff.mpr hne⟩
  refine ⟨(g * f (pre w j), j), ?_⟩
  unfold track
  dsimp only
  rw [mul_inv_cancel_right]

theorem track_stable (s : G × Phase w) :
    track w f (adv w (rightPerm f) s) = track w f s := by
  rcases s with ⟨v,i⟩
  change track w f (step (rightPerm f) (rhs w i) v, nxt w i) = track w f (v,i)
  rw [step_act, act_regular]
  have h := congrArg f (pre_step w i)
  rw [_root_.map_mul, _root_.map_mul, apply_ite f, _root_.map_one] at h
  unfold track
  dsimp only
  have hx : f (mk [rhs w i]) =
      (f (pre w i))⁻¹ * ((if (nxt w i).val = 0 then f (mk w) else 1) *
        f (pre w (nxt w i))) := by
    rw [← h, inv_mul_cancel_left]
  rw [hx, ← mul_assoc, ← mul_assoc, mul_inv_cancel_right]
  apply QuotientGroup.mk_mul_of_mem
  split
  · exact Subgroup.mem_zpowers _
  · exact Subgroup.one_mem _

private theorem pow_inv_nat {H : Type} [Group H] [Finite H] (a : H) (k : ℕ) :
    ∃ m : ℕ, a ^ m = (a ^ k)⁻¹ := by
  apply (Submonoid.mem_powers_iff _ _).mp
  apply mem_powers_iff_mem_zpowers.mpr
  exact (Subgroup.zpowers a).inv_mem ((Subgroup.zpowers a).pow_mem (Subgroup.mem_zpowers _) k)

theorem coset_eq [Finite G] (g a b : G)
    (h : (QuotientGroup.mk a : G ⧸ Subgroup.zpowers g) = QuotientGroup.mk b) :
    ∃ m : ℕ, a * g ^ m = b := by
  have hh := mem_powers_iff_mem_zpowers.mpr (QuotientGroup.eq.mp h)
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp hh
  exact ⟨n, by rw [hn, mul_inv_cancel_left]⟩

theorem track_laps (i : Phase w) (hi : i.val = 0) (v : G) (k : ℕ) :
    (adv w (rightPerm f) ^ (k * w.length)) (v,i) = (v * f (mk w) ^ k, i) := by
  induction k with
  | zero => simp
  | succ k hk =>
    rw [Nat.succ_mul, Nat.add_comm, pow_add, Equiv.Perm.mul_apply, hk,
      adv_lap _ _ _ _ hi, act_regular, pow_succ, mul_assoc]

theorem track_orbit [Fintype G] (s t : G × Phase w) :
    track w f s = track w f t ↔ ∃ n : ℕ, (adv w (rightPerm f) ^ n) s = t := by
  classical
  constructor
  · intro h
    rcases s with ⟨a,i⟩
    rcases t with ⟨b,j⟩
    obtain ⟨m, hm⟩ := coset_eq (f (mk w)) (a * (f (pre w i))⁻¹) (b * (f (pre w j))⁻¹) h
    let z : Phase w := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
    let σ := adv w (rightPerm f)
    obtain ⟨k, hk⟩ := pow_inv_nat σ i.val
    have ha : (σ ^ k) (a,i) = (a * (f (pre w i))⁻¹,z) := by
      rw [hk, Equiv.Perm.inv_eq_iff_eq]
      dsimp only [σ]
      rw [adv_prefix _ _ _ _ (show z.val = 0 from rfl) i, act_regular, inv_mul_cancel_right]
    refine ⟨j.val + (m * w.length + k), ?_⟩
    rw [pow_add, Equiv.Perm.mul_apply, pow_add, Equiv.Perm.mul_apply, ha,
      track_laps _ _ _ (show z.val = 0 from rfl), hm, adv_prefix _ _ _ _ (show z.val = 0 from rfl),
      act_regular, inv_mul_cancel_right]
  · rintro ⟨n, rfl⟩
    induction n with
    | zero => simp
    | succ n hn => rw [pow_succ', Equiv.Perm.mul_apply, track_stable, hn]

theorem track_odd [Fintype G] [Fintype (Tracks w f)] (ho : Odd (Fintype.card G)) :
    Odd (Fintype.card (Tracks w f)) := by
  have hh := (Subgroup.zpowers (f (mk w))).index_mul_card
  rw [Subgroup.index_eq_card] at hh
  have h : Odd (Nat.card (Tracks w f) * Nat.card (Subgroup.zpowers (f (mk w)))) := by
    rw [hh, Nat.card_eq_fintype_card]
    exact ho
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.odd_mul.mp h).1

end K2085.Regular
