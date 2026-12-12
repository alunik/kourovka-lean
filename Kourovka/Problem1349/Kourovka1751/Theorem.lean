import Kourovka1751.Assembly
import Kourovka1751.Bound
import Kourovka1751.Reduction
import Kourovka1751.Code
import Kourovka1751.Prefixes

/-!
Kourovka 17.51 (E. G. Zelenyuk and I. V. Protasov). The dense fibers
of a map to ℕ give a partition into countably infinitely many pieces.
In the discrete case the trivial subgroup already violates hno.
-/
set_option autoImplicit false
open Set
universe u
namespace K1751

theorem kourovka_17_51 {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (hnd : ¬ DiscreteTopology G)
    (hno : ¬ ∃ H : Subgroup G, IsOpen (H : Set G) ∧ (H : Set G).Countable ∧
      ∀ x ∈ H, x * x = 1) :
    ∃ c : G → ℕ, ∀ n : ℕ, Dense {x : G | c x = n} := by
  by_contra hr
  obtain ⟨k,hb⟩ := exists_bound (G := G) hr
  apply hno
  refine assemble (k := k) ?_ ?_ ?_ ?_ ?_ _ G rfl hb
  · intro X _ _ _ _ h H
    exact bound_subgroup h H
  · intro X _ _ _ _ hu h ih
    exact smallBase hu h ih
  · intro X _ _ _ _ B hu h hc hl
    exact finiteReduction hu h hc hl
  · intro X I _ _ _ _ _ _ _ B R hc h
    exact prefixes R hc h
  · intro X I _ _ _ _ _ _ _ B R hc hm hg hv h
    exact coding R hc hm hg hv h

theorem two_dense_pieces {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (hnd : ¬ DiscreteTopology G)
    (hno : ¬ ∃ H : Subgroup G, IsOpen (H : Set G) ∧ (H : Set G).Countable ∧
      ∀ x ∈ H, x * x = 1) :
    ∃ A : Set G, Dense A ∧ Dense Aᶜ := by
  obtain ⟨c, hc⟩ := kourovka_17_51 hnd hno
  refine ⟨{x | c x = 0}, hc 0, (hc 1).mono ?_⟩
  intro x hx
  exact fun he => Nat.one_ne_zero ((show c x = 1 from hx).symm.trans he)

end K1751
