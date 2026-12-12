import Kourovka1490.ExcessBracketWindow
import Kourovka1490.SpectralExtractOrder

/-!
A pair of nonzero constant shifts supplies all finite intervals needed in
the order extraction. Each interval uses its own coefficients.
-/

namespace Kourovka1490.Excess

open Kourovka1489
open scoped commutatorElement

variable {G : Type*} [Group G] [Finite G] {p b M k B D m : ℕ} [Fact p.Prime]
  {e : ℕ → G} {x z : G} {a : ZMod p}

theorem supply (hg : IsPGroup p G) (hl : ∀ i, b ≤ i → i ≤ M → Line p e i)
    (hx : ∀ i, b ≤ i → i+1 ≤ M → ShiftAt p e x 1 1 i)
    (hz : ∀ i, b ≤ i → i+k ≤ M → ShiftAt p e z k a i)
    (ha : a ≠ 0) (hk : 1 ≤ k) (hb : b ≤ B) (hm : m ≤ M)
    (ho : ∀ i j, B ≤ i → B ≤ j → i+j+D ≤ m →
      ⁅gamma G i,gamma G j⁆ ≤ gamma G (i+j+D)) :
    ∃ c : ℕ → ℕ → ZMod p, Spectral.RelationLaws B D k m
      (fun i j D => ⁅gamma G i,gamma G j⁆ ≤ gamma G (i+j+D)) c := by
  obtain ⟨c,h⟩ := exists_window hg (e := e)
    (fun i hi hi' => hl i (hb.trans hi) (hi'.trans hm)) ho
  refine ⟨c,?_,?_,?_,?_,?_⟩
  · intro i j hi hj hij
    exact h.recurrence hg (g := x) (k := 1) (a := 1) le_rfl one_ne_zero
      (fun t ht ht' => hx t (hb.trans ht) (ht'.trans hm)) hi hj hij
  · intro i j hi hj hij
    exact h.recurrence hg (g := z) hk ha
      (fun t ht ht' => hz t (hb.trans ht) (ht'.trans hm)) hi hj hij
  · exact fun _ _ hi hj hij => h.alternating hg hi hj hij.le
  · exact fun _ _ _ hi hj hr hij => h.jacobi hg hi hj hr hij
  · exact fun _ _ hi hj hij => h.nonzero hg hi hj hij

end Kourovka1490.Excess
