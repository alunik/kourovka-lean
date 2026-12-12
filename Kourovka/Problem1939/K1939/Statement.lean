import K1939.Defs
set_option autoImplicit false
namespace K1939

/-- Every subdirect product is a subgroup of a product. -/
structure HereditarySolubleFormation (C : (G : Type) → [Group G] → Prop) : Prop where
  inhabited : ∃ (G : Type) (_ : Group G) (_ : Finite G), C G
  soluble : ∀ (G : Type) [Group G] [Finite G], C G → Group.IsSolvable G
  subgroup : ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H]
    (f : G →* H), Function.Injective f → C H → C G
  image : ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H]
    (f : G →* H), Function.Surjective f → C G → C H
  product : ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
    C G → C H → C (G × H)

def Saturated (C : (G : Type) → [Group G] → Prop) : Prop :=
  ∀ (G : Type) [Group G] [Finite G], C (G ⧸ frattini G) → C G

/-- The negation of the proposed implication in S. F. Kamornikov's Problem 19.39. -/
def Counterexample : Prop :=
  ∃ C : (G : Type) → [Group G] → Prop,
    HereditarySolubleFormation C ∧
    (∀ (G : Type) [Group G] [Finite G], Critical C G →
      (Nat.card G).Prime ∨ Critical Super G) ∧
    ¬ Saturated C

end K1939
