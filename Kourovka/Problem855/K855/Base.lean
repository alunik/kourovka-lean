import Mathlib
noncomputable section
namespace K855
universe u
abbrev Cls := (G : Type u) → [Group G] → Prop
def Fits {G H : Type u} [Group G] [Group H] (s : Finset G) (f : G → H) : Prop :=
  Set.InjOn f ↑s ∧ ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s → f (a*b) = f a * f b
def Approx (S : Cls.{u}) (G : Type u) [Group G] : Prop :=
  ∀ s : Finset G, ∃ (H : Type u) (_ : Group H), S H ∧ ∃ f : G → H, Fits s f
structure QVar where
  holds : Cls.{u}
  unit : holds (ULift.{u} Unit)
  pair : ∀ {G H : Type u} [Group G] [Group H], holds G → holds H → holds (G × H)
  local_closed : ∀ {G : Type u} [Group G], Approx holds G → holds G
instance : CoeFun QVar.{u} (fun _ => Cls.{u}) := ⟨QVar.holds⟩
def res (A : QVar.{u}) (G : Type u) [Group G] : Subgroup G :=
  ⨅ (Y : Type u) (_ : Group Y) (_ : A Y) (f : G →* Y), f.ker
def Ext (A B : Cls.{u}) (G : Type u) [Group G] : Prop :=
  ∃ (Y : Type u) (_ : Group Y) (f : G →* Y), A f.ker ∧ B Y
def SClass (B D : QVar.{u}) (U : Type u) [Group U] : Prop :=
  ∃ (Y : Type u) (_ : Group Y) (f : U →* Y), B Y ∧ Function.Injective f ∧ ∀ x, f x ∈ res D Y
end K855
