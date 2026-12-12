import K1845.Statement
import K1845.Filter

namespace K1845
open Subgroup

variable {G : Type*} [Group G]

theorem doubling {v i : ℕ} (hi : 1 ≤ i) (hv : Subgroup.derivedSeries G v ≤ L G i)
    (w : ℕ) : Subgroup.derivedSeries G (v+w) ≤ L G (2^w * i) := by
  induction w with
  | zero => simpa using hv
  | succ w ih =>
    have hpos : 1 ≤ 2^w * i := Nat.mul_pos (by exact pow_pos (by decide) _) hi
    rw [← Nat.add_assoc, Subgroup.derivedSeries_succ, pow_succ', Nat.mul_assoc, two_mul]
    exact (commutator_mono ih ih).trans (commL hpos hpos)

theorem finish {s a b : ℕ} (_ha : 2 ≤ a) (hb : 2 ≤ b) (ha' : a ≤ (s+2)^2)
    (he : ⁅L G a,L G a⁆ = L G b)
    (hf : L G b = ⊥ ∨ ⁅L G ((s+2)^2*b),L G ((s+2)^2*b)⁆ = ⊥) :
    Subgroup.derivedSeries G (4 * (Nat.log 2 (s + 2) + 1) + 2) = ⊥ := by
  let d := Nat.log 2 (s+2) + 1
  have hpow : (s+2)^2 ≤ 2^(2*d) := by
    rw [Nat.mul_comm 2 d, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (s+2)).le 2
  have start : Subgroup.derivedSeries G 0 ≤ L G 1 := le_rfl
  have step : Subgroup.derivedSeries G (2*d) ≤ L G a := by
    have h := doubling le_rfl start (2*d)
    rw [zero_add, mul_one] at h
    exact h.trans (antiL (ha'.trans hpow))
  have step' : Subgroup.derivedSeries G (2*d+1) ≤ L G b := by
    rw [Subgroup.derivedSeries_succ, ← he]
    exact commutator_mono step step
  change Subgroup.derivedSeries G (4*d+2) = ⊥
  apply eq_bot_iff.mpr
  rcases hf with z | z
  · exact (Subgroup.derivedSeries_antitone G (by omega : 2*d+1 ≤ 4*d+2)).trans
      (step'.trans z.le)
  · have hl : Subgroup.derivedSeries G (2*d+1+2*d) ≤ L G ((s+2)^2*b) :=
      (doubling (by omega) step' (2*d)).trans (antiL (Nat.mul_le_mul_right _ hpow))
    rw [show 4*d+2 = 2*d+1+2*d+1 by omega, Subgroup.derivedSeries_succ]
    exact (commutator_mono hl hl).trans z.le

end K1845
