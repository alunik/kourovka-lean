import K1845.Defs

namespace K1845
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G]

theorem rotate {A B C N : Subgroup G} [N.Normal]
    (h1 : ⁅⁅B,C⁆,A⁆ ≤ N) (h2 : ⁅⁅C,A⁆,B⁆ ≤ N) : ⁅⁅A,B⁆,C⁆ ≤ N := by
  let f := QuotientGroup.mk' N
  have test (S : Subgroup G) : S ≤ N ↔ S.map f = ⊥ := by
    simp only [Subgroup.map_eq_bot_iff, f, QuotientGroup.ker_mk']
  rw [test, map_commutator, map_commutator] at h1 h2 ⊢
  exact commutator_commutator_eq_bot_of_rotate h1 h2

theorem commL {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : ⁅L G i, L G j⁆ ≤ L G (i+j) := by
  induction j, hj using Nat.le_induction generalizing i with
  | base => rw [L_one, L_step hi]
  | succ j hj ih =>
    rw [L_step hj, commutator_comm]
    apply rotate
    · rw [commutator_comm ⊤, ← L_step hi]
      exact (ih (i := i+1) (by omega)).trans (antiL (by omega))
    · rw [← Nat.add_assoc, L_step (by omega : 1 ≤ i+j)]
      exact commutator_mono_left (ih hi)

theorem Lmem {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    {x y : G} (hx : x ∈ L G i) (hy : y ∈ L G j) : ⁅x,y⁆ ∈ L G (i+j) :=
  commL hi hj (commutator_mem_commutator hx hy)

theorem L_step_left {i : ℕ} (hi : 1 ≤ i) : L G (i+1) = ⁅(⊤ : Subgroup G), L G i⁆ := by
  rw [L_step hi, commutator_comm]

theorem next_mem {i : ℕ} (hi : 1 ≤ i) (x : G) {y : G} (hy : y ∈ L G i) :
    ⁅x,y⁆ ∈ L G (i+1) := by
  rw [L_step_left hi]
  exact commutator_mem_commutator (mem_top x) hy

end K1845
