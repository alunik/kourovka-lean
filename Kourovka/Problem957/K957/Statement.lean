import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.SetTheory.Cardinal.NatCard

/-! The finite-group vocabulary for Skiba's Kourovka problem 9.57. -/
namespace K957

structure FG where
  carrier : Type
  [group : Group carrier]
  [finite : Finite carrier]

attribute [instance] FG.group FG.finite

instance : CoeSort FG Type := ⟨FG.carrier⟩

def quotient (G : FG) (N : Subgroup G) [N.Normal] : FG :=
  letI : Finite (G ⧸ N) := Finite.of_surjective _ (QuotientGroup.mk'_surjective N)
  ⟨G ⧸ N⟩

def Separates (s : Set FG) (E : FG) : Prop :=
  ∀ e : E, e ≠ 1 → ∃ U ∈ s, ∃ f : E →* U, Function.Surjective f ∧ f e ≠ 1

/-- Finite quotient of a subdirect product, allowing a trivial source. -/
def cover (s : Set FG) : Set FG :=
  { G | ∃ E : FG, ∃ f : E →* G, Function.Surjective f ∧ Separates s E }

/-- The nonempty convention. Separation in a finite group is finite subdirect closure. -/
structure IsForm (s : Set FG) : Prop where
  image : ∀ {G H : FG} (f : G →* H), Function.Surjective f → G ∈ s → H ∈ s
  subdirect : ∀ {G : FG}, Separates s G → G ∈ s

/-- Generation defined independently by the least upper bound. -/
def gen (s : Set FG) : Set FG :=
  { G | ∀ x : Set FG, IsForm x → s ⊆ x → G ∈ x }

def join (x y : Set FG) := gen (x ∪ y)

def Distributive (F : Set FG) : Prop :=
  ∀ x y z : Set FG, IsForm x → IsForm y → IsForm z →
    x ⊆ F → y ⊆ F → z ⊆ F →
    z ∩ join x y = join (z ∩ x) (z ∩ y)

def AtomOver {G : Type} [Group G] (T A : Subgroup G) : Prop :=
  T < A ∧ ∀ N : Subgroup G, N.Normal → T < N → N ≤ A → N = A

structure Diagram {G : Type} [Group G] (T A B C : Subgroup G) : Prop where
  ab : A ⊓ B = T
  ac : A ⊓ C = T
  bc : B ⊓ C = T
  jac : A ⊔ B = A ⊔ C
  jbc : A ⊔ B = B ⊔ C
  atomA : AtomOver T A
  atomB : AtomOver T B
  atomC : AtomOver T C
  essential : ∀ N : Subgroup G, N.Normal → T < N → T < N ⊓ (A ⊔ B)

/-- Quotients of subdirect powers common to at least one pair of positions. -/
def common (X Y Z : FG) : Set FG :=
  (cover {X} ∩ cover {Y}) ∪ (cover {X} ∩ cover {Z}) ∪ (cover {Y} ∩ cover {Z})

def GroupTest (F : Set FG) : Prop :=
  ∀ G ∈ F, ∀ (T A B C : Subgroup G) [T.Normal] [A.Normal] [B.Normal] [C.Normal],
    Diagram T A B C →
    quotient G T ∈ cover (common (quotient G A) (quotient G B) (quotient G C))

end K957
