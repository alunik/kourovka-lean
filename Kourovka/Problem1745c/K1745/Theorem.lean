import K1745.Counting
import K1745.Subgroups
import K1745.Order
import K1745.Powers
import K1745.Witness
import K1745.Obstruction

/-! A counterexample to Vdovin and Revin's Kourovka Notebook problem 17.45(c).
The orders and normality give the Sylow tower H > D > 1 of type (5,11).
The two subgroup maps perform right conjugation, first by g and then by x. -/
namespace K1745

theorem kourovka_17_45c :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (H D : Subgroup G),
      Nat.Coprime (Nat.card H) H.index ∧
      Nat.card H = 5 * 11 ^ 6 ∧
      D ≤ H ∧ (D.subgroupOf H).Normal ∧ Nat.card D = 11 ^ 6 ∧
      ∃ (L : Subgroup G) (g : G), L ≤ H ∧
        ∀ x ∈ H ⊔ L.map (MulAut.conj (g⁻¹)).toMonoidHom,
          ¬ ((L.map (MulAut.conj (g⁻¹)).toMonoidHom).map
            (MulAut.conj (x⁻¹)).toMonoidHom ≤ H) := by
  have cardH : Nat.card H = 5 * 11 ^ 6 := card_monomial
  have cardD : Nat.card D = 11 ^ 6 := card_diagonal
  obtain ⟨a, g, ha, hz, hb⟩ := witness
  refine ⟨G, inferInstance, finite_G, H, D, hall_of_card H cardH, cardH,
    D_le_H, D_normal, cardD, Subgroup.zpowers a, g, Subgroup.zpowers_le.mpr ha, ?_⟩
  exact avoid (J := H) (fun _ h => monomial_pres h) (fun _ h => monomial_good h) hz hb

end K1745
