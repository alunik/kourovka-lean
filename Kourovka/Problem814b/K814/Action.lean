import K814.Chart
namespace K814

def Ranked {G : Type} [Group G] (w : G → ℕ) (n : ℕ) (ρ : G →* Equiv.Perm Vec) : Prop :=
  (∀ x, Tri (ρ x) n) ∧ (∀ x j, w x < j → ∀ z, ρ x z j = z j) ∧
    ∀ x, x ≠ 1 → ¬ ∀ z, ρ x z (w x) = z (w x)

def Regular {G : Type} [Group G] {w : G → ℕ} (C : Chart w) (x : G) (z : IVec) : IVec :=
  fun i => z i + C.c (x * C.d z) i - C.c (C.d z) i

def CommonAction : Prop :=
  ∀ {A G : Type} [Group A] [Group G] {n : ℕ} {u : A → ℕ} {w : G → ℕ}
    {r : A → A → Prop} {s : G → G → Prop}, ISeries r → ISeries s →
    Indexing r n u → Indexing s n w →
    ∀ (B : Chart u) (_ : Chart w) (f : A →* G), (∀ x, w (f x) = u x) →
    ∃ ρ : G →* Equiv.Perm Vec, Ranked w n ρ ∧
      ∀ a z, ρ (f a) (up z) = up (Regular B a z)
end K814
