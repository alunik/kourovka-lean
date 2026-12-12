import Kourovka1489.Series

/-!
Kourovka 14.90, Fernández-Alcober. Mathlib's lower series starts at index
zero with the whole group. The Notebook's i-th term is gamma G (i-1).
The n,e,a class count is exactly the formula on p. 84. The threshold is
chosen before both the prime and the group. We include i = c+1.
-/

namespace Kourovka1490
open Kourovka1489
open scoped commutatorElement
universe u

def UniformCoincidence : Prop :=
  ∀ a : ℕ, ∃ t : ℕ, 1 ≤ t ∧ ∀ p n e : ℕ, p.Prime → e ≤ 1 →
    ∀ (G : Type u) [Group G] [Finite G], Nat.card G = p ^ (2*n + e) →
      Nat.card (ConjClasses G) = HallCount p n e a →
      ∀ i : ℕ, t ≤ i → i ≤ Group.nilpotencyClass G + 1 →
        (⊤ : Subgroup G).lowerCentralSeries (i-1) =
          Subgroup.upperCentralSeries G (Group.nilpotencyClass G + 1 - i)

def ExactCenter (G : Type u) [Group G] (d : ℕ) : Prop :=
  ∀ x : G, (∀ y : G, ⁅x,y⁆ ∈ gamma G (d+1)) → x ∈ gamma G d

def Detect (G : Type u) [Group G] (d : ℕ) : Prop :=
  ∀ x : G, x ∈ gamma G d → (∀ y : G, ⁅x,y⁆ ∈ gamma G (d+2)) → x ∈ gamma G (d+1)

variable {G : Type u} [Group G]

theorem ExactCenter.succ {d : ℕ} (h : ExactCenter G d) (hd : Detect G d) :
    ExactCenter G (d+1) := by
  intro x hx
  exact hd x (h x fun y => Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G)
    (Nat.le_succ (d+1)) (hx y)) hx

theorem ExactCenter.propagate {b d : ℕ} (h : ExactCenter G b)
    (hstep : ∀ t, b ≤ t → t < d → Detect G t) (hbd : b ≤ d) :
    ExactCenter G d := by
  induction d, hbd using Nat.le_induction with
  | base => exact h
  | succ t ht ih =>
    exact (ih (fun i hi hi' => hstep i hi (by omega))).succ (hstep t ht (by omega))

theorem exactCenter_zero (G : Type u) [Group G] : ExactCenter G 0 :=
  fun x _ => Subgroup.mem_top x

theorem coincidence_at [Group.IsNilpotent G] (d k : ℕ)
    (hc : d + k = Group.nilpotencyClass G)
    (hz : ∀ t, d ≤ t → t < d+k → ExactCenter G t) :
    gamma G d = Subgroup.upperCentralSeries G k := by
  induction k generalizing d with
  | zero =>
    rw [Nat.add_zero] at hc
    rw [hc, Subgroup.upperCentralSeries_zero]
    exact Subgroup.lowerCentralSeries_nilpotencyClass
  | succ k ih =>
    have he := ih (d+1) (by omega) (fun t ht he => hz t (by omega) (by omega))
    ext x
    rw [Subgroup.mem_upperCentralSeries_succ_iff, ← he]
    exact ⟨fun hx y => Subgroup.commutator_mem_commutator hx (Subgroup.mem_top y),
      hz d le_rfl (by omega) x⟩

theorem coincidence_from [Group.IsNilpotent G] {b : ℕ} (h : ExactCenter G b)
    (hs : ∀ t, b ≤ t → t+1 < Group.nilpotencyClass G → Detect G t)
    (i : ℕ) (hi : b+1 ≤ i) (hi' : i ≤ Group.nilpotencyClass G + 1) :
    gamma G (i-1) = Subgroup.upperCentralSeries G (Group.nilpotencyClass G + 1 - i) := by
  apply coincidence_at _ _ (by omega)
  intro t ht ht'
  exact h.propagate (fun k hk hk' => hs k hk (by omega)) (by omega)

end Kourovka1490
