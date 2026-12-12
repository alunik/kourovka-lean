import K131.Defs
namespace K131

def Run {X : Type} (G : PG X) : ℕ → Prop
  | 0 => G = ⊥
  | n+1 => ∃ x, 1 < wt G x ∧ Largest G x ∧ Run (stab G x) n

def Answer : Prop :=
  ∀ t : ℕ, ∃ (X : Type) (_ : Fintype X) (G : PG X),
    Nontrivial X ∧ Prim G ∧
    (∃ b : Fin 3 → X, ∀ g ∈ G, (∀ i, g (b i) = b i) → g = 1) ∧
    (∀ x y : X, ∃ g ∈ G, g ≠ 1 ∧ g x = x ∧ g y = y) ∧
    ∃ m ≥ t, Run G m

end K131
