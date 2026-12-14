import K814.Extension

namespace K814
/-- The countable overlap case of Leinen Proposition 9.2. -/
def Amalgamation : Prop :=
  ∀ {A U V : Type} [Group A] [Group U] [Group V]
    [Group.FG A] [Countable U] [Countable V],
    LN U → LN V → ∀ (s : U → U → Prop) (t : V → V → Prop), ISeries s → ISeries t →
    ∀ (i : A →* U) (j : A →* V), Function.Injective i → Function.Injective j →
    (∀ x y, s (i x) (i y) ↔ t (j x) (j y)) →
    ∃ (W : Type) (_ : Group W) (f : U →* W) (g : V →* W), LN W ∧
      Function.Injective f ∧ Function.Injective g ∧ ∀ x, f (i x) = g (j x)

/-- Leinen Proposition 9.3, choosing one series on the controller by 9.1. -/
def Controllers : Prop :=
  ∀ {A : Type} [Group A] [Group.FG A], LN A → ∀ r : A → A → Prop, ISeries r →
    ∃ (U : Type) (_ : Group U) (_ : Group.FG U) (i : A →* U),
      LN U ∧ Function.Injective i ∧ (∃ s : U → U → Prop, ISeries s) ∧
      ∀ t : U → U → Prop, ISeries t → ∀ x y, t (i x) (i y) ↔ r x y

def SeriesExistence : Prop :=
  ∀ {G : Type} [Group G] [Countable G], LN G → ∃ r : G → G → Prop, ISeries r

def CountClosed : Prop := ∃ (G : Type) (_ : Group G) (_ : Countable G), Closed G

def LocalFiniteLevels : Prop :=
  ∀ {G : Type} [Group G] [Group.FG G], LN G → ∀ r : G → G → Prop, ISeries r →
    ∃ S : Set G, S.Finite ∧ ∀ x, ∃ y ∈ S, r x y ∧ r y x

theorem ISeries.pull {G H : Type} [Group G] [Group H] {r : H → H → Prop}
    (s : ISeries r) (f : G →* H) (inj : Function.Injective f) :
    ISeries (fun x y => r (f x) (f y)) := by
  refine ⟨fun _ => s.refl _, fun a b => s.trans a b, fun _ _ => s.total _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; simp only [map_one]; exact s.bot _
  · intro x h; rw [map_one] at h; exact inj ((s.sep _ h).trans (map_one f).symm)
  · intro x y z a b; rw [map_mul]; exact s.mul a b
  · intro x; rw [map_inv]; exact s.inv _
  · intro x n hn; rw [map_pow]; exact s.iso _ n hn
  · intro x y hx; simp only [map_mul,map_inv]
    exact s.central _ _ (fun h => hx (inj (h.trans (map_one f).symm)))
  · intro x y hx h1 h2
    simpa only [map_mul,map_zpow] using
      s.rankOne (f x) (f y) (fun h => hx (inj (h.trans (map_one f).symm))) h1 h2

end K814
