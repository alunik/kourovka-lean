import Mathlib

set_option autoImplicit false
namespace K1828

/-- A finite group in the small universe. -/
structure FG where
  carrier : Type
  [grp : Group carrier]
  [fin : Finite carrier]

attribute [instance] FG.grp FG.fin
instance : CoeSort FG Type := ⟨FG.carrier⟩

/-- Binary subdirect closure and quotient closure. The empty class is allowed. -/
structure IsFormation (C : Set FG) : Prop where
  quot : ∀ {X Y : FG}, X ∈ C → ∀ p : X →* Y, Function.Surjective p → Y ∈ C
  subdirect : ∀ {X Y Z : FG}, X ∈ C → Y ∈ C →
    ∀ (p : Z →* X) (q : Z →* Y), Function.Surjective p → Function.Surjective q →
      Function.Injective (fun z => (p z, q z)) → Z ∈ C

/-- Intersection of all ordinary formations containing X. -/
def form (X : FG) : Set FG := {Y | ∀ C : Set FG, IsFormation C → X ∈ C → Y ∈ C}

end K1828
