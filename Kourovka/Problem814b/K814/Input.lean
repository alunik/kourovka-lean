import K814.Partial
import K814.Rank

namespace K814
variable {G : Type} [Group G]

def Same (x y : G) : Prop := R x y ∧ R y x

def Miss (A : Subgroup G) (x : G) : Prop := ∀ a : A, ¬ Same a.val x

def Gap (A : Subgroup G) (u v : G) : Prop :=
  ∀ a : A, (R a.val u ↔ R a.val v) ∧ (R u a.val ↔ R v a.val)

structure Basic (G : Type) [Group G] : Prop where
  laws : Laws G
  hom : ∀ p : Part G, (∀ x y : p.D, R (p.f x) (p.f y) ↔ R x.val y.val) →
    ∃ e : G ≃* G, ∀ x : p.D, e x.val = p.f x
  between : ∀ (A : Subgroup G), A.FG → ∀ a b : G, R a b → ¬ R b a →
    ∃ z : G, R a z ∧ ¬ R z a ∧ R z b ∧ ¬ R b z ∧ Miss A z
  avoid : ∀ (A B : Subgroup G), A.FG → B.FG → ∀ z : G, Miss A z →
    ∃ u : G, Miss B u ∧ Miss A u ∧ Gap A u z

def Move (G : Type) [Group G] : Prop :=
  ∀ A : Subgroup G, A.FG → ∀ u v : G, Miss A u → Miss A v → Gap A u v →
    ∃ e : G ≃* G, (∀ a : A, e a.val = a.val) ∧ Same (e u) v

def InsertLevel (G : Type) [Group G] : Prop :=
  ∀ (A : Subgroup G), A.FG → ∀ t : G, Miss A t →
   ∃ c : G, Same c t ∧ ∀ y ∈ A ⊔ Subgroup.closure ({c} : Set G), Same y t ∨ ∃ a : A, Same y a.val

def Omit (G : Type) [Group G] : Prop :=
  ∀ a b : G, R a b → ¬ R b a →
    ∃ (f : G →* G) (z : G), Function.Injective f ∧ R (f a) z ∧
    (∀ x, ¬ Same (f x) z) ∧ ∀ t, R (f b) t → ∃ x, Same t (f x)
end K814
