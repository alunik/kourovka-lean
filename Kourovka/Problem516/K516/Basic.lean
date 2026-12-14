import Mathlib

noncomputable section
namespace K516

abbrev F := FreeGroup Bool

def x : F := FreeGroup.of false
def y : F := FreeGroup.of true

def FreePair {G : Type*} [Group G] (u v : G) : Prop :=
  Function.Injective (FreeGroup.lift (fun b : Bool => if b then v else u))

def FreeFour {G : Type*} [Group G] (p q u v : G) : Prop :=
  Function.Injective (FreeGroup.lift ![p,q,u,v])

def ComplexLinear (G : Type) [Group G] : Prop :=
  ∃ n : ℕ, ∃ ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ, Function.Injective ρ

def LocallyLinear (G : Type) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → ComplexLinear H

def EmbedsInFP (G : Type) [Group G] : Prop :=
  ∃ (H : Type) (_ : Group H), Group.IsFinitelyPresented H ∧
    ∃ f : G →* H, Function.Injective f

end K516

