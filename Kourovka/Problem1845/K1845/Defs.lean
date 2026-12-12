import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Solvable
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

noncomputable section
namespace K1845
open Subgroup
open scoped commutatorElement

def L (G : Type*) [Group G] (i : ℕ) : Subgroup G :=
  (⊤ : Subgroup G).lowerCentralSeries (i-1)

variable {G : Type*} [Group G]
instance instNormalL (i : ℕ) : (L G i).Normal := by
  unfold L
  infer_instance

theorem antiL : Antitone (L G) :=
  fun _ _ h => Subgroup.lowerCentralSeries_antitone _ (Nat.sub_le_sub_right h 1)

@[simp] theorem L_one : L G 1 = ⊤ := rfl
theorem L_step {i : ℕ} (hi : 1 ≤ i) : L G (i+1) = ⁅L G i, (⊤ : Subgroup G)⁆ := by
  unfold L
  rw [show i+1-1 = i-1+1 by omega, lowerCentralSeries_succ]

structure MaxClass (G : Type*) [Group G] (p n : ℕ) : Prop where
  big : 3 ≤ n
  card : Nat.card G = p^n
  last : L G n = ⊥
  prior : L G (n-1) ≠ ⊥

structure Coord (G : Type*) [Group G] (p i : ℕ) where
  val : G → ZMod p
  mul : ∀ {x y : G}, x ∈ L G i → y ∈ L G i → val (x*y) = val x + val y
  ker : ∀ {x : G}, x ∈ L G i → (val x = 0 ↔ x ∈ L G (i+1))
  surj : ∀ z, ∃ x ∈ L G i, val x = z

end K1845
