import K20111.LiftingChannel
import K20111.LiftingFamily
import K20111.Triple

/-! From two pure symbols to an entire tail of an arbitrary abstract subgroup. -/
noncomputable section
open MvPowerSeries
namespace K20111

open Lifting

/-- One triple of slots corrects terms divisible by one specified power of a variable.
At step r, the unknown multiplier has order at least D+r-(d+m) ≥ m+r. -/
private theorem piece_family {N : Subgroup G} {m D d : ℕ} {g : G} {i : Bool}
    (hm : 2 ≤ m) (hn : NormalIn N m) (hd : 2 ≤ d) (hg : g ∈ N)
    (hp : symbol d g (vec i (X i ^ d))) (hD : d+m+m ≤ D) (j : Bool) :
    Nonempty (Family (Fin 3) N m D (Piece i j (d+m) D)) := by
  obtain ⟨L, h₁, hmem, hcont, hstep⟩ := triple hm hn hd hg hp j
  refine ⟨⟨L, h₁, hmem, ?_, ?_⟩⟩
  · intro q' q n h₂ hq' hq hclose
    exact level_div_iff.mp
      (hcont q' q n h₂ hq' hq (fun a => level_div_iff.mpr (hclose a)))
  · rintro r _ ⟨H, hH, rfl⟩ q hq
    obtain ⟨q', hq', hclose, hs⟩ := hstep (D+r-(d+m)) H (by omega) hH q hq
    rw [show d+m+(D+r-(d+m)) = D+r by omega] at hs
    exact ⟨q', hq', fun a => (level_div_iff.mp (hclose a)).mono (by omega), hs⟩

/-- The interpolating map has precisely twelve slots. The limiting tuple is
admissible, hence its image lies in N even without a closedness assumption. -/
theorem lift_tail {N : Subgroup G} {m : ℕ} (hm : 2 ≤ m) (hn : NormalIn N m)
    (hp : ∀ i : Bool, ∃ d : ℕ, 2 ≤ d ∧ ∃ g ∈ N, symbol d g (vec i (X i ^ d))) :
    ∃ d : ℕ, 2 ≤ d ∧ ∀ g, level d g → g ∈ N := by
  obtain ⟨u, hu, a, ha, sa⟩ := hp false
  obtain ⟨v, hv, b, hb, sb⟩ := hp true
  let D := u+v+3*m
  have hD : 2 ≤ D := by dsimp [D]; omega
  have component (j : Bool) :
      Nonempty (Family (Bool × Fin 3) N m D (Component j D)) := by
    obtain ⟨A⟩ := piece_family (D := D) hm hn hu ha sa (by dsimp [D]; omega) j
    obtain ⟨B⟩ := piece_family (D := D) hm hn hv hb sb (by dsimp [D]; omega) j
    exact ⟨A.join B hD (decompose_component (by dsimp [D]; omega) j)⟩
  obtain ⟨C⟩ := component false
  obtain ⟨E⟩ := component true
  let L : Family (Bool × Bool × Fin 3) N m D (fun r => Deep (D+r)) :=
    C.join E hD decompose_pair
  exact ⟨D, hD, L.tail hm⟩

end K20111
