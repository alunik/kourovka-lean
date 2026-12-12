import Mathlib

/-! The problem is relative to finite groups. The ambient group can be replaced
by the join. We use binary subdirect products and quotients by normal subgroups.
Isomorphism invariance is included in closure under surjections. -/

set_option autoImplicit false
namespace K1810

abbrev GroupClass := ∀ (G : Type), [Group G] → Prop

structure IsFittingFormation (F : GroupClass) : Prop where
  trivial : F (Unit)
  quotient : ∀ {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    (f : G →* H), Function.Surjective f → F G → F H
  subdirect : ∀ {G H K : Type} [Group G] [Group H] [Group K] [Finite G] [Finite H] [Finite K]
    (f : G →* H) (g : G →* K), Function.Surjective f → Function.Surjective g →
    f.ker ⊓ g.ker = ⊥ → F H → F K → F G
  normal : ∀ {G : Type} [Group G] [Finite G] (X : Subgroup G), X.Normal → F G → F X
  product : ∀ {G : Type} [Group G] [Finite G] (X Y : Subgroup G),
    X.Normal → Y.Normal → X ⊔ Y = ⊤ → F X → F Y → F G

/-- Intersection of kernels of all finite F-quotients. -/
def residual (F : GroupClass) (G : Type) [Group G] : Subgroup G :=
  sInf {N : Subgroup G | ∃ (H : Type) (_ : Group H) (_ : Finite H)
    (f : G →* H), Function.Surjective f ∧ F H ∧ f.ker = N}

def Question : Prop :=
  ∀ F : GroupClass, IsFittingFormation F →
    ∀ (G : Type) [Group G] [Finite G] (U V : Subgroup G),
      U.IsSubnormal → V.IsSubnormal → U ⊔ V = ⊤ →
        residual F G = (residual F U).map U.subtype ⊔ (residual F V).map V.subtype

end K1810
