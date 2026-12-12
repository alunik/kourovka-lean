import K937.CocyclePole

namespace K937

open Pole

/-- Lift a central double cover by a quadratic Artin–Schreier equation. The pole
can be made arbitrarily large and odd without changing the prescribed cover. -/
theorem highPole {F : DV} {H E : Type} [Group H] [Group E] [Finite H] [Finite E]
    (A : Act F H) (p : E →* H) (hp : Function.Surjective p) (hk : Nat.card p.ker = 2)
    (r : ℤ) :
    ∃ (a : F.K) (b : E → F.K), a ≠ 0 ∧ F.v a < -r ∧ Odd (F.v a) ∧
      (∀ g h, b (g*h) = b g + A.ρ (p g) (b h)) ∧
      (∀ g, A.ρ (p g) a + a = b g ^ 2 + b g) ∧
      (∀ g, p g = 1 → b g = 0 → g = 1) := by
  classical
  let _ := Fintype.ofFinite H
  obtain ⟨e, he⟩ := trace_one A
  obtain ⟨a, b, hb, ha, hk'⟩ := extension_cocycle A p hp hk e he
  let L := max (max r 0) (max (-F.v a) (-F.v e))
  have hL : 0 ≤ L := by dsimp only [L]; omega
  have hr : r ≤ L := by dsimp only [L]; omega
  obtain ⟨t, hit, ht⟩ := no_bounded_pole A e he a L hL
    (Or.inr (by dsimp only [L]; omega)) (Or.inr (by dsimp only [L]; omega))
  obtain ⟨u, hn, hv, hod⟩ := odd_representative (a+t) L hL ht
  refine ⟨a+t+(u^2+u), fun g => b g + (A.ρ (p g) u + u), hn, by omega, hod, ?_, ?_, ?_⟩
  · intro g h
    dsimp only
    rw [hb, map_mul p, act_mul, map_add, map_add]
    conv_lhs => rw [← add_zero (_ + _), ← F.twice (A.ρ (p g) u)]
    abel
  · intro g
    rw [wp_add, wp_add, ← ha, map_add, map_add, hit, map_add, map_pow]
    conv_rhs => rw [← add_zero (_ + _), ← F.twice t]
    abel
  · intro g hg h
    dsimp only at h
    rw [hg, act_one, F.twice, add_zero] at h
    exact hk' g hg h

end K937
