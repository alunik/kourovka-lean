import K2148.Marking
import Mathlib.GroupTheory.GroupAction.Quotient

namespace K2148
structure Cay (G : Type) [Group G] where
  d : G → G → ℕ
  self : ∀ x, d x x = 0
  sep : ∀ {x y}, d x y = 0 → x = y
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  left : ∀ g x y, d (g*x) (g*y) = d x y
  split : ∀ (x y : G) (i : ℕ), i ≤ d x y → ∃ z, d x z = i ∧ d x z + d z y = d x y

namespace Cay
variable {G : Type} [Group G] (X : Cay G)

def Between (x y z : G) : Prop := X.d x z + X.d z y = X.d x y
def Proper : Prop := ∀ (x : G) (r : ℕ), Set.Finite {y | X.d x y ≤ r}
def Thin (D : ℕ) : Prop := ∀ (a b c x : G), X.Between a b x →
  ∃ y, (X.Between a c y ∨ X.Between c b y) ∧ X.d x y ≤ D

end Cay
def At {G : Type} [Group G] {H : Subgroup G} (U : G ⧸ H) (x : G) : Prop :=
  QuotientGroup.mk x = U

namespace Cay
variable {G : Type} [Group G] (X : Cay G) {H : Subgroup G}

noncomputable def dist (a : G) (U : G ⧸ H) : ℕ :=
  sInf {i | ∃ x, At U x ∧ X.d a x = i}

def Nearest (a : G) (U : G ⧸ H) (x : G) : Prop := At U x ∧ X.d a x = X.dist a U

theorem nearest (a : G) (U : G ⧸ H) : ∃ x, X.Nearest a U x := by
  obtain ⟨x,hx⟩ := QuotientGroup.mk_surjective U
  exact Nat.sInf_mem (s := {i | ∃ y, At U y ∧ X.d a y = i}) ⟨X.d a x, x, hx, rfl⟩

theorem dist_le (a : G) {U : G ⧸ H} {x : G} (hx : At U x) : X.dist a U ≤ X.d a x := by
  exact Nat.sInf_le (s := {i | ∃ y, At U y ∧ X.d a y = i}) (show ∃ y, At U y ∧ X.d a y = X.d a x from ⟨x, hx, rfl⟩)

theorem dist_zero {a : G} {U : G ⧸ H} : X.dist a U = 0 ↔ At U a := by
  constructor
  · intro he
    obtain ⟨x, hx, hd⟩ := X.nearest a U
    rwa [X.sep (hd.trans he)]
  · intro ha
    exact Nat.eq_zero_of_le_zero (by simpa only [X.self] using X.dist_le a ha)

theorem dist_tri (a b : G) (U : G ⧸ H) : X.dist a U ≤ X.d a b + X.dist b U := by
  obtain ⟨x,hx,hd⟩ := X.nearest b U
  rw [← hd]
  exact (X.dist_le a hx).trans (X.tri _ _ _)

def Convex (H : Subgroup G) (R : ℕ) : Prop :=
  ∀ (U : G ⧸ H) (x y z : G), At U x → At U y → X.Between x y z → X.dist z U ≤ R

def Shortcuts (Y : Cay G) (H : Subgroup G) : Prop :=
  ∀ a b, Y.d a b ≤ 1 ↔ X.d a b ≤ 1 ∨ (QuotientGroup.mk a : G ⧸ H) = QuotientGroup.mk b

def Cross (U : G ⧸ H) (a b : G) : Prop := X.d a b = X.dist a U + 1 + X.dist b U
end Cay
end K2148
