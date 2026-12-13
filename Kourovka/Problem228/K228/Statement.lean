import K228.Basic

namespace K228
universe u

/-- The relation is preserved by each left and right multiplication. -/
def BiInvariant (G : Type u) [Group G] (r : G → G → Prop) : Prop :=
  ∀ a b c : G, r a b → r (c * a) (c * b) ∧ r (a * c) (b * c)

/-- Every two-sided partial order extends to a two-sided linear order. -/
def ProOrderable (H : Type u) [Group H] : Prop :=
  ∀ p : PartialOrder H, BiInvariant H p.le →
    ∃ l : LinearOrder H, BiInvariant H l.le ∧ ∀ a b : H, p.le a b → l.le a b

/-- An embedding preserving the chosen bi-order into a pro-orderable group. -/
def Answer (G : Type u) [Group G] [LinearOrder G] : Prop :=
  ∃ (H : Type u) (_ : Group H) (_ : LinearOrder H) (_ : MulLeftMono H)
    (_ : MulRightMono H) (f : G →* H),
    Function.Injective f ∧ StrictMono f ∧ ProOrderable H

/-- The intersection property for old witnesses after one enlargement. -/
def Round (G : Type u) [Group G] [LinearOrder G] : Prop :=
  ∃ (H : Type u) (_ : Group H) (_ : LinearOrder H) (_ : MulLeftMono H)
    (_ : MulRightMono H) (f : G →* H), StrictMono f ∧
      ∀ a u v : G, 1 < a → N a u → N a v → Meets (f u) (f v)

end K228
