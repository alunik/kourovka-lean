import K1845.Filter

namespace K1845
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G]

/-- The centralizer of layer two cannot act twice successively across a layer
on which it has just acted trivially.  This form uses subgroup commutators. -/
theorem double_step (Y : Subgroup G) [Y.Normal]
    (h2 : ⁅L G 2,Y⁆ ≤ L G 4) {i : ℕ} (hi : 2 ≤ i)
    (hy : ⁅L G i,Y⁆ ≤ L G (i+2)) :
    ⁅⁅L G (i+1),Y⁆,Y⁆ ≤ L G (i+4) := by
  have h1 : ⁅L G (i+1), Y⁆ ≤ ⁅L G 2,L G i⁆ ⊔ L G (i+3) := by
    rw [L_step (by omega : 1 ≤ i)]
    apply rotate
    · have hle : ⁅(⊤ : Subgroup G),Y⁆ ≤ L G 2 := commutator_mono le_rfl le_top
      exact le_sup_of_le_left (commutator_mono_left hle)
    · rw [commutator_comm Y]
      apply le_sup_of_le_right
      rw [show i+3 = (i+2)+1 from rfl, L_step (by omega : 1 ≤ i+2)]
      exact commutator_mono_left hy
  apply (commutator_mono_left h1).trans
  rw [commutator_sup_right]
  apply sup_le
  · apply rotate
    · exact (commutator_mono_left hy).trans (commL (by omega) (by decide))
    · rw [commutator_comm Y]
      exact (commutator_mono_left h2).trans
        ((commL (by decide : 1 ≤ 4) (by omega : 1 ≤ i)).trans (antiL (by omega)))
  · rw [show i+4 = i+3+1 from rfl, L_step (by omega : 1 ≤ i+3)]
    exact commutator_mono_right le_top

/-- The defining conditions for a two-step centralizer. -/
structure Line (p i : ℕ) (Y : Subgroup G) : Prop where
  card : Nat.card G = Nat.card Y * p
  normal : Y.Normal
  small : ⁅L G i,Y⁆ ≤ L G (i+2)
  shift : ∀ g : G, g ∉ Y → ∀ z ∈ L G i, z ∉ L G (i+1) → ⁅g,z⁆ ∉ L G (i+2)

end K1845
