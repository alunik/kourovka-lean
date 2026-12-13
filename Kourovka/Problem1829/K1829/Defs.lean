import Mathlib

set_option autoImplicit false
namespace K1829

abbrev GClass := ∀ (G : Type), [Group G] → Prop

def Abnormal {G : Type} [Group G] (A : Subgroup G) : Prop :=
  ∀ g : G, ∀ H : Subgroup G, A ≤ H → (∀ a ∈ A, g * a * g⁻¹ ∈ H) → g ∈ H

def Covers {G : Type} [Group G] (A B : Subgroup G) : Prop :=
  ∀ g : G, ∃ a ∈ A, ∃ b ∈ B, a * b = g

structure Rules (F : GClass) : Prop where
  one : F (PUnit.{1})
  finite : ∀ {G : Type} [Group G], F G → Finite G
  solv : ∀ {G : Type} [Group G], F G → Group.IsSolvable G
  iso : ∀ {G H : Type} [Group G] [Group H], (G ≃* H) → F G → F H
  normal : ∀ {G : Type} [Group G], F G → ∀ N : Subgroup G, N.Normal → F N
  join : ∀ {G : Type} [Group G] [Finite G] (A B : Subgroup G),
    A.Normal → B.Normal → F A → F B → A ⊔ B = ⊤ → F G
  abnormal : ∀ {G : Type} [Group G] [Finite G] (A B : Subgroup G), Group.IsSolvable G →
    Abnormal A → Abnormal B → F A → F B → Covers A B → F G

def Formation (F : GClass) : Prop :=
  (∀ {G H : Type} [Group G] [Group H] (f : G →* H),
    Function.Surjective f → F G → F H) ∧
  (∀ {G : Type} [Group G] [Finite G] (N M : Subgroup G) [N.Normal] [M.Normal],
    F (G ⧸ N) → F (G ⧸ M) → F (G ⧸ (N ⊓ M)))

def Image (F : GClass) (H : Type) [Group H] : Prop :=
  ∃ (L : Type) (_ : Group L) (_ : F L) (f : L →* H), Function.Surjective f

def Spec (F : GClass) (p : ℕ) : Prop :=
  p.Prime ∧ ∃ (L : Type) (_ : Group L) (_ : F L), p ∣ Nat.card L

def AllP (F : GClass) (p : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsPGroup p G → F G

def Acts (F : GClass) (p q : ℕ) : Prop :=
  ∀ (Q U : Type) [Group Q] [Group U] [Finite Q] [Finite U],
    IsPGroup q Q → IsPGroup p U → IsCyclic U → ∀ φ : U →* MulAut Q, F (Q ⋊[φ] U)

def Related (F : GClass) (p q : ℕ) : Prop :=
  p = q ∨ (Acts F p q ∧ Acts F q p)

def Clean (F : GClass) (G : Type) [Group G] : Prop :=
  Group.IsSolvable G ∧ (∀ p : ℕ, p.Prime → p ∣ Nat.card G → Spec F p) ∧
  ∀ (p q : ℕ), p.Prime → q.Prime → ¬Related F p q →
    ∀ x y : G, IsPGroup p (Subgroup.zpowers x) →
      IsPGroup q (Subgroup.zpowers y) → Commute x y

def FixedFree {V R : Type} [Group V] [Group R] (φ : R →* MulAut V) : Prop :=
  ∀ v : V, (∀ r, φ r v = v) → v = 1

def TransRule (F : GClass) : Prop :=
  ∀ {p r q : ℕ}, Spec F p → Spec F r → Spec F q →
    Related F p r → Related F r q → Related F p q

def SeedRule (F : GClass) : Prop :=
  ∀ {p q : ℕ}, p.Prime → q.Prime → p ≠ q →
  ∀ {V P : Type} [Group V] [Group P] [Finite V] [Finite P],
    IsPGroup q V → (∀ v w : V, Commute v w) → Nontrivial V → Nat.card P = p →
    ∀ (φ : P →* MulAut V), FixedFree φ → Image F (V ⋊[φ] P) → Related F p q

end K1829
