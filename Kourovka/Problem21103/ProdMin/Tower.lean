import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Order.Filter.Basic

noncomputable section
namespace ProdMin

open Filter

def Minimal (G : Type) [Group G] [t : TopologicalSpace G] : Prop :=
  ∀ s : TopologicalSpace G, t ≤ s → @T2Space G s → @IsTopologicalGroup G s _ → s = t

structure Tower where
  N : ℕ → Type
  grp : ∀ n, Group (N n)
  T : ℕ → Type
  p : ∀ n, N n →* Equiv.Perm (T n)
  h : ∀ n, N (n+1) →* N n
  z : ∀ n, N n
  nz : ∀ n, z n ≠ 1
  kill : ∀ n (a : N (n+1)), (∀ t, p (n+1) a t = t) → h n a = 1
  detect : ∀ n (B : Set (N n)),
    (∀ t : T n, ∃ a ∈ B, a ≠ 1 ∧ a ≠ z n ∧ p n a t = t) →
    ∃ a ∈ B, ∃ b ∈ B, a * b = z n * (b * a)
  I : Type
  l : Filter I
  ne : l.NeBot
  x : ∀ n, I → N n
  xne : ∀ i, x 0 i ≠ 1
  bond : ∀ n i, h n (x (n+1) i) = x n i
  fixT : ∀ n (t : T n), ∀ᶠ i in l, p n (x n i) t = t
  fixN : ∀ n (a : N n), ∀ᶠ i in l, x n i * a = a * x n i

attribute [instance] Tower.grp
end ProdMin
