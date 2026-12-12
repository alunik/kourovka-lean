import K131.Step

namespace K131

/-- Counterexamples to Cameron's greedy base conjecture, Kourovka 13.31. -/
theorem kourovka_13_31 : Answer := by
  intro t
  obtain ⟨k,hk,h⟩ := supply_all (t+1)
  obtain ⟨X,finX,G,a,B,_,hn,hG,hL,_,hB,hsize⟩ := h 1 3
  have hnt : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos : 0 < B := by
    by_contra! he
    rw [show B = 0 by omega, zero_pow (by omega : k ≠ 0)] at hsize
    omega
  obtain ⟨T,hT⟩ := hB
  let i : Fin B := ⟨0,hpos⟩
  refine ⟨X,finX,G,hnt,hG,⟨T i,fun g hg he => (hT i i g hg he).2⟩,
    no_pair hL hG.1, ?_⟩
  have ht (x : X) : wt G x = Fintype.card X := by
    have he : Orb G x = Set.univ := Set.eq_univ_of_forall (hG.1 x)
    rw [wt, he]
    let e : (Set.univ : Set X) ≃ X := Equiv.Set.univ X
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  have hprefix : Long G (t+3) := by
    rw [Long]
    refine ⟨a, ?_, fun y => ?_, hL⟩
    · rw [ht]; omega
    · rw [ht,ht]
  obtain ⟨m,hm,hr⟩ := extend_prefix hprefix
  exact ⟨m, by omega,hr⟩

end K131
