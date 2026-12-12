import Mathlib
import Kourovka1490.SpectralGroupCore
import Kourovka1490.ExcessBracketSupply

/-!
# Spectral obstruction on a finite sequence of cyclic group layers
-/

namespace Kourovka1490.Spectral
open Kourovka1489

theorem group_obstruction {G : Type*} [Group G] [Finite G] {p b R M k : ℕ}
    [Fact p.Prime] {e : ℕ → G} {x z : G} {a : ZMod p}
    (hp : p.Prime) (hg : IsPGroup p G)
    (hnp : cutoff b R ≤ p) (hnm : cutoff b R ≤ M)
    (hk : 2 ≤ k) (hk' : k ≤ b+R+8)
    (hdiag : ∀ i, b ≤ i → 2*i+R+8 ≤ M →
      ¬ ⁅gamma G i,gamma G i⁆ ≤ gamma G (2*i+R+6))
    (hl : ∀ i, b ≤ i → i ≤ M → Excess.Line p e i)
    (hx : ∀ i, b ≤ i → i+1 ≤ M → Excess.ShiftAt p e x 1 1 i)
    (hz : ∀ i, b ≤ i → i+k ≤ M → Excess.ShiftAt p e z k a i)
    (ha : a ≠ 0) : False := by
  obtain ⟨f, hf⟩ := group_extraction (p := p) (k := k) hdiag
    (fun B D m hB hm ho => Excess.supply hg hl hx hz ha (by omega) hB hm ho)
  exact cutoff_forbids hp hnp hnm hk hk' hf

#print axioms group_obstruction

end Kourovka1490.Spectral
