import Mathlib.GroupTheory.IsSubnormal
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Tactic.Group

set_option autoImplicit false
universe u
namespace Cartesian

abbrev Cls := ∀ (G : Type u), [Group G] → Prop

def Generates (C : Cls.{u}) (G : Type u) [Group G] : Prop :=
  ∀ M : Subgroup G, (∀ N : Subgroup G, N.Normal → C N → N ≤ M) → M = ⊤

structure Radical (C : Cls.{u}) : Prop where
  image : ∀ {G H : Type u} [Group G] [Group H] (f : G →* H), Function.Surjective f → C G → C H
  normal : ∀ {G : Type u} [Group G] (N : Subgroup G), N.Normal → C G → C N
  join : ∀ {G : Type u} [Group G], Generates C G → C G

def Products (C : Cls.{u}) : Prop :=
  ∀ (I : Type u) (G : I → Type u) [∀ i, Group (G i)], (∀ i, C (G i)) → C (∀ i, G i)

def Abelian (G : Type u) [Group G] : Prop := ∀ x y : G, x * y = y * x

def w {G : Type u} [Group G] (a x : G) : G := a * x * a⁻¹ * x⁻¹

def Depth {G : Type u} [Group G] (H : Subgroup G) (d : ℕ) : Prop :=
  ∀ a : H, ∀ x : G, (w (a : G))^[d] x ∈ H

def EC {S : Type u} (x : ℕ → S) (s : S) : Prop := ∃ n, ∀ k, n ≤ k → x k = s

def Full {S G : Type u} [Group S] [Group G] (f : G →* (ℕ → S)) (m : ℕ) : Prop :=
  ∀ y : ℕ → S, (∃ s, EC y s) → (∀ k, k < m → y k = 1) → ∃ x, f x = y

structure Seed (S : Type u) [Group S] where
  b : S
  t : S
  ne : b ≠ 1
  fixed : w t b = b

structure Family where
  ι : Type u
  G : ι → Type u
  str : ∀ i, Group (G i)
  rank : ι → Ordinal.{u}

attribute [instance] Family.str
abbrev Family.total (A : Family.{u}) := ∀ i, A.G i

structure Piece (G : Type u) [Group G] where
  source : Family.{u}
  C : Subgroup source.total
  normal : C.Normal
  q : C →* G
  image : q.range.Normal

def Cover {G : Type u} [Group G] (x : G) (L R : Piece G) : Prop :=
  ∃ z ∈ Subgroup.center G, ∃ a ∈ L.q.range, ∃ b ∈ R.q.range, x = z * a * b

inductive Ranked : Ordinal.{u} → Cls.{u} where
  | build {r : Ordinal.{u}} {G : Type u} [Group G]
    (L R : G → Piece G) (covers : ∀ x, Cover x (L x) (R x))
    (ll : ∀ x i, (L x).source.rank i < r) (lr : ∀ x i, (R x).source.rank i < r)
    (il : ∀ x i, Ranked ((L x).source.rank i) ((L x).source.G i))
    (ir : ∀ x i, Ranked ((R x).source.rank i) ((R x).source.G i)) :
    Ranked r G

def Built : Cls.{u} := fun G _ => ∃ r, Ranked r G

def Ready (A : Family.{u}) : Prop := ∀ i, Ranked (A.rank i) (A.G i)

end Cartesian
