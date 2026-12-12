import Mathlib

/-! Fixed data for the classification of the pullbacks in Kourovka 11.50. -/
set_option autoImplicit false
noncomputable section
namespace K1150
universe w u v

variable {G : Type w} [AddCommGroup G]

def multiples (n : ℕ) (G : Type w) [AddCommGroup G] : AddSubgroup G where
  carrier := {x | ∃ a : G, n • a = x}
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a+b, smul_add _ _ _⟩
  neg_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, smul_neg _ _⟩

variable {A : Type u} {C : Type v} [AddCommGroup A] [AddCommGroup C]
def middle (n : ℕ) (f : C →+ A ⧸ multiples n A) : AddSubgroup (A × C) where
  carrier := {x | QuotientAddGroup.mk' (multiples n A) x.1 = f x.2}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, map_add] at *
    rw [hx, hy]
  neg_mem' := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg, map_neg] at *
    rw [hx]

def lower (n : ℕ) (u v : G →+ G) : AddSubgroup (G × G) where
  carrier := {z | ∃ a b : G, n • a + v b = z.1 ∧ u a + n • b = z.2}
  zero_mem' := by exact ⟨0, 0, by simp⟩
  add_mem' := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ ⟨a,b,h,k⟩ ⟨a',b',h',k'⟩
    refine ⟨a+a', b+b', ?_, ?_⟩
    · rw [smul_add, map_add, add_add_add_comm, h, h']; rfl
    · rw [map_add, smul_add, add_add_add_comm, k, k']; rfl
  neg_mem' := by
    rintro ⟨x,y⟩ ⟨a,b,h,k⟩
    refine ⟨-a, -b, ?_, ?_⟩
    · rw [smul_neg, map_neg, ← neg_add, h]; rfl
    · rw [map_neg, smul_neg, ← neg_add, k]; rfl

abbrev Triple (n : ℕ) (G : Type w) [AddCommGroup G] :=
  Σ u : G →+ G, Σ v : G →+ G, AddSubgroup ((G × G) ⧸ lower n u v)

def selected {n : ℕ} (t : Triple n G) (z : G × G) : Prop :=
  QuotientAddGroup.mk' (lower n t.1 t.2.1) z ∈ t.2.2

/-- A zero kernel in each coordinate on L and then on S modulo the projected L.
The subgroup S of the ambient quotient must lie in R/L. -/
def Valid {n : ℕ} (t : Triple n G) : Prop :=
  let u := t.1
  let v := t.2.1
  let L := lower n u v
  (∀ x, v (u x) = n • n • x ∧ u (v x) = n • n • x) ∧
  (∀ z ∈ L, z.1 = 0 → z = 0) ∧
  (∀ z ∈ L, z.2 = 0 → z = 0) ∧
  (∀ z, selected t z → u z.1 = n • z.2 ∧ v z.2 = n • z.1) ∧
  (∀ z, selected t z → (∃ l ∈ L, l.1 = z.1) → z ∈ L) ∧
  (∀ z, selected t z → (∃ l ∈ L, l.2 = z.2) → z ∈ L)

def Matches {n : ℕ} (X Y : AddSubgroup G) (t : Triple n G) : Prop :=
  Valid t ∧
  (∀ x, x ∈ X ↔ ∃ z, selected t z ∧ x - z.1 ∈ multiples n G) ∧
  (∀ y, y ∈ Y ↔ ∃ z, selected t z ∧ y - z.2 ∈ multiples n G)

def Represents {n : ℕ} {X Y : AddSubgroup G} (h : X ≃+ Y) (t : Triple n G) : Prop :=
  ∀ z, selected t z ↔ ∃ x : X, (x : G) = z.1 ∧ (h x : G) = z.2

def HasBound {n : ℕ} (t : Triple n G) : Prop :=
  ∀ s ∈ t.2.2, n • s = 0

end K1150

namespace K1150

/-- Exactness of the five-term sequence with zero objects at both ends. -/
def ShortExact.{u,w,v} {A : Type u} {E : Type w} {C : Type v}
    [AddCommGroup A] [AddCommGroup E] [AddCommGroup C]
    (i : A →+ E) (r : E →+ C) : Prop :=
  Function.Injective i ∧ Function.Surjective r ∧
    ∀ e : E, r e = 0 ↔ ∃ a : A, i a = e

section Maps
universe u v
variable {A : Type u} {C : Type v} [AddCommGroup A] [AddCommGroup C]

/-- The left map of the pullback extension. -/
def middleIn (n : ℕ) (f : C →+ A ⧸ multiples n A) : A →+ middle n f where
  toFun a := ⟨(n • a, 0), by
    change QuotientAddGroup.mk' (multiples n A) (n • a) = f 0
    rw [map_zero]
    exact (QuotientAddGroup.eq_zero_iff (n • a)).2 ⟨a, rfl⟩⟩
  map_zero' := by
    apply Subtype.ext
    change (n • (0 : A), (0 : C)) = (0, 0)
    rw [smul_zero]
  map_add' a b := by
    apply Subtype.ext
    change (n • (a + b), (0 : C)) = (n • a + n • b, 0 + 0)
    rw [smul_add, add_zero]

/-- The right map of the pullback extension. -/
def middleOut (n : ℕ) (f : C →+ A ⧸ multiples n A) : middle n f →+ C where
  toFun x := x.val.2
  map_zero' := rfl
  map_add' _ _ := rfl

end Maps

/-- Each pullback gives an exact sequence. If n kills C, every exact sequence
with these end groups is isomorphic to one of them over the identity endpoints. -/
def Realizes.{w,u,v} (n : ℕ) (A : Type u) (C : Type v)
    [AddCommGroup A] [AddCommGroup C] : Prop :=
  (∀ f : C →+ A ⧸ multiples n A, ShortExact (middleIn n f) (middleOut n f)) ∧
  ((∀ c : C, n • c = 0) →
    ∀ (E : Type w) [AddCommGroup E] (i : A →+ E) (r : E →+ C),
      ShortExact i r →
      ∃ (f : C →+ A ⧸ multiples n A) (h : E ≃+ middle n f),
        (∀ a : A, h (i a) = middleIn n f a) ∧
        ∀ e : E, middleOut n f (h e) = r e)

end K1150
