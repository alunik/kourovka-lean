import K814.Chart

namespace K814
def IterateLaw : Prop :=
  ∀ {G : Type} [Group G] {w : G → ℕ} {n : ℕ}
    {r : G → G → Prop}, ISeries r → Indexing r n w →
    ∀ (C : Chart w) (F : ℤ → G → G), (∀ x, F 0 x = x) →
    (∀ a x, F (a+1) x = F 1 (F a x)) →
    (∀ x y, F 1 (x*y) = F 1 x * F 1 y) →
    (∀ x, w (F 1 x) = w x) →
    (∀ x i, w x ≤ i → C.c (F 1 x) i = C.c x i) →
    ∀ {X J : Type} (v : J → X → ℚ) (x : X → G) (b : X → ℤ) (i : ℕ),
      Pol v (fun t => (b t : ℚ)) →
      (∀ j, i < j → Pol v (fun t => (C.c (x t) j : ℚ))) →
      Pol v (fun t => (C.c (F (b t) (x t)) i : ℚ) - C.c (x t) i)

end K814
