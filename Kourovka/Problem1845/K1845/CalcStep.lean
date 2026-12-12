import K1845.Calc
import K1845.Filter

/-! Derivation identity in a shifted factor of the lower central series. -/
noncomputable section
namespace K1845.Coord
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G] {p i j k : ℕ} {A B : Subgroup G}

theorem comm_right_inv (d : Coord G p k) (hk : 1 ≤ k) (hb : ⁅A,B⁆ ≤ L G k)
    {x y : G} (hx : x ∈ A) (hy : y ∈ B) :
    d.val ⁅x,y⁻¹⁆ = -d.val ⁅x,y⁆ := by
  apply eq_neg_of_add_eq_zero_left
  rw [← d.comm_right_mul hk hb hx (B.inv_mem hy) hy, inv_mul_cancel,
    commutatorElement_one_right, d.one]

/-- The action of g on a commutator in layer k is a derivation in layer k+1.
The order k can exceed i+j. -/
theorem derivation (d : Coord G p (k+1)) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (h : ⁅L G i,L G j⁆ ≤ L G k)
    (hl : ⁅L G (i+1),L G j⁆ ≤ L G (k+1))
    (hr : ⁅L G i,L G (j+1)⁆ ≤ L G (k+1))
    (he : ⁅L G (i+1),L G (j+1)⁆ ≤ L G (k+2))
    (g : G) {x y : G} (hx : x ∈ L G i) (hy : y ∈ L G j) :
    d.val ⁅g,⁅x,y⁆⁆ = d.val ⁅⁅g,x⁆,y⁆ + d.val ⁅x,⁅g,y⁆⁆ := by
  have ha : ⁅(⊤ : Subgroup G),⁅L G i,L G j⁆⁆ ≤ L G (k+1) := by
    rw [L_step_left hk]
    exact commutator_mono_right h
  have hb : ⁅L G i,⁅L G j,(⊤ : Subgroup G)⁆⁆ ≤ L G (k+1) := by
    rw [← L_step hj]
    exact hr
  have hc : ⁅L G j,⁅(⊤ : Subgroup G),L G i⁆⁆ ≤ L G (k+1) := by
    rw [← L_step_left hi, commutator_comm]
    exact hl
  have ea : ⁅⁅L G i,(⊤ : Subgroup G)⁆,⁅L G i,L G j⁆⁆ ≤ L G (k+2) := by
    rw [← L_step hi]
    exact (commutator_mono_right h).trans
      ((commL (by omega : 1 ≤ i+1) hk).trans (antiL (by omega)))
  have eb : ⁅⁅L G j,L G i⁆,⁅L G j,(⊤ : Subgroup G)⁆⁆ ≤ L G (k+2) := by
    rw [← L_step hj, commutator_comm (L G j) (L G i)]
    exact (commutator_mono_left h).trans
      ((commL hk (by omega : 1 ≤ j+1)).trans (antiL (by omega)))
  have ec : ⁅⁅(⊤ : Subgroup G),L G j⁆,⁅(⊤ : Subgroup G),L G i⁆⁆ ≤ L G (k+2) := by
    rw [← L_step_left hi, ← L_step_left hj, commutator_comm]
    exact he
  have hk' : 1 ≤ k+1 := by omega
  have hJ := d.jacobi hk' ha hb hc ea eb ec (mem_top g) hx hy
  rw [← commutatorElement_inv g y, d.comm_right_inv hk' hr hx (next_mem hj g hy),
    d.switch hk' hl (next_mem hi g hx) hy] at hJ
  rw [add_assoc, ← neg_add, ← sub_eq_add_neg, sub_eq_zero] at hJ
  exact hJ.trans (add_comm _ _)

end K1845.Coord
