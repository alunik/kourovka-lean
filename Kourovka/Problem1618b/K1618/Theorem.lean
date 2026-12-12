import K1618.Base
import K1618.Assembly

/-! V. V. Bludov, Kourovka Notebook 16.18(b). Relative convexity is existential
in the two-sided order and uniqueness is taken over subgroups. -/
set_option autoImplicit false
namespace K1618

theorem kourovka_16_18b (n : ℕ) (hn : 4 < n) :
    ∃ (K : Type) (_ : Group K), (∃ a b : K, Subgroup.closure {a,b} = ⊤) ∧
      Subgroup.derivedSeries K n = ⊥ ∧ Subgroup.derivedSeries K (n-1) ≠ ⊥ ∧
      ∃! N : Subgroup K, N ≠ ⊥ ∧ N ≠ ⊤ ∧ N.Normal ∧
        ∃ (_ : LinearOrder K), MulLeftMono K ∧ MulRightMono K ∧
          Set.OrdConnected (N : Set K) :=
  from_base base_two n hn
end K1618
