import K814.Classic

namespace K814

/-- Only the finite generation case, including the induced-series guarantee. -/
def FiniteAmalgam : Prop :=
  ∀ {A U V : Type} [Group A] [Group U] [Group V]
    [Group.FG A] [Group.FG U] [Group.FG V],
    LN U → LN V → ∀ (s : U → U → Prop) (t : V → V → Prop), ISeries s → ISeries t →
    ∀ (i : A →* U) (j : A →* V), Function.Injective i → Function.Injective j →
    (∀ x y, s (i x) (i y) ↔ t (j x) (j y)) →
    ∃ (W : Type) (_ : Group W) (_ : Group.FG W) (r : W → W → Prop)
      (f : U →* W) (g : V →* W), LN W ∧ ISeries r ∧
      Function.Injective f ∧ Function.Injective g ∧ (∀ x, f (i x) = g (j x)) ∧
      (∀ x y, r (f x) (f y) ↔ s x y) ∧ (∀ x y, r (g x) (g y) ↔ t x y)

def ForcePair : Prop :=
  ∀ {G : Type} [Group G] [Group.FG G], LN G → ∀ r : G → G → Prop, ISeries r →
    ∀ a b : G, r a b → ¬ r b a →
    ∃ (W : Type) (_ : Group W) (_ : Group.FG W) (s : W → W → Prop) (f : G →* W),
      LN W ∧ ISeries s ∧ Function.Injective f ∧ (∀ x y, s (f x) (f y) ↔ r x y) ∧
      ∀ t : W → W → Prop, ISeries t → ¬t (f b) (f a)

end K814
