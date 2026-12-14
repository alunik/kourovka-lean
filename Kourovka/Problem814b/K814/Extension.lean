import K814.Series
import K814.Closed

namespace K814

/-- Flag-preserving extension on finitely generated overgroups,
in the parametrization where a common subgroup sits in the source. -/
def Extends (G : Type) [Group G] : Prop :=
  ∀ {W : Type} [Group W], LN W → ∀ r : W → W → Prop, ISeries r →
    ∀ (B : Subgroup W), B.FG → ∀ (A : Subgroup W), A.FG → ∀ h : A ≤ B,
    ∀ i : A →* G, Function.Injective i →
      (∀ x y : A, R (i x) (i y) ↔ r x.val y.val) →
      ∃ j : B →* G, Function.Injective j ∧
        (∀ x : A, j (Subgroup.inclusion h x) = i x) ∧
        ∀ x y : B, R (j x) (j y) ↔ r x.val y.val

end K814
