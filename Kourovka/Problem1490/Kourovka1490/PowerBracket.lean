import Kourovka1490.PowerOperator

/-!
# Bracket support and torsion

A surviving nonlinear bracket either contains an entry with positive exponent,
which is killed by p, or it consists only of copies of v and vanishes by
alternation. Thus this part of the argument does not need pA₃ = 0.
-/

namespace Kourovka1490.Power

open Finset

variable {A : Type*} [AddCommGroup A] {p : ℕ}

/-- The pieces of a filtered bracket needed for the calculation. -/
structure Filtration (p : ℕ) (A : Type*) [AddCommGroup A] where
  layer : ℕ → AddSubgroup A
  base : ∀ v : A, v ∈ layer 2
  cutoff : ∀ i x, p+1 < i → x ∈ layer i → x = 0
  br : A →+ (A →+ A)
  alt : ∀ x, br x x = 0
  bracket : ∀ i j x y, x ∈ layer i → y ∈ layer j → br x y ∈ layer (i+j)

namespace Filtration

variable (F : Filtration p A) (D : A →+ A)

def Raises : Prop := ∀ i x, x ∈ F.layer i → D x ∈ F.layer (i+1)

theorem iter_mem (hD : F.Raises D) (v : A) (n : ℕ) :
    iter D v n ∈ F.layer (2+n) := by
  induction n with
  | zero => exact F.base v
  | succ n ih =>
    rw [iter_eq, Function.iterate_succ_apply', ← iter_eq]
    exact hD (2+n) _ ih

theorem nil (hD : F.Raises D) (v : A) : iter D v p = 0 :=
  F.cutoff (2+p) _ (by omega) (F.iter_mem D hD v p)

/-- The list records the exponents on the leaves, in bracket order. -/
inductive Word (v : A) : List ℕ → A → Prop
  | atom (b : ℕ) : Word v [b] (iter D v b)
  | node {u w : List ℕ} {x y : A} :
      Word v u x → Word v w y → Word v (u++w) (F.br x y)

theorem word_mem (hD : F.Raises D) {v z : A} {l : List ℕ} (h : F.Word D v l z) :
    z ∈ F.layer (2*l.length+l.sum) := by
  induction h with
  | atom b => simpa using F.iter_mem D hD v b
  | @node u w x y hu hw ihu ihw =>
    have ha := F.bracket _ _ x y ihu ihw
    rw [List.length_append, List.sum_append,
      show 2*(u.length+w.length)+(u.sum+w.sum) =
        2*u.length+u.sum+(2*w.length+w.sum) by omega]
    exact ha

theorem word_torsion (hk : ∀ x, p • D x = 0) {v z : A} {l : List ℕ}
    (h : F.Word D v l z) : (l = [0] ∧ z = v) ∨ p • z = 0 := by
  induction h with
  | atom b =>
    cases b with
    | zero => exact Or.inl ⟨rfl, rfl⟩
    | succ b => exact Or.inr (iter_torsion D (hk v) b)
  | @node u w x y hu hw ihu ihw =>
    right
    rcases ihu with ⟨_,rfl⟩ | hx
    · rcases ihw with ⟨_,rfl⟩ | hy
      · rw [F.alt, smul_zero]
      · rw [← map_nsmul, hy, map_zero]
    · let f : A →+ A :=
        { toFun := fun t => F.br t y
          map_zero' := by simp
          map_add' := by intro a b; simp }
      change p • f x = 0
      rw [← map_nsmul, hx, map_zero]

/-- A scalar coefficient on the final bracket is represented by an additive
map. In particular this permits multiplication by any integer invertible
modulo p and its inverse on an abelian p-group. -/
theorem bracket_zero (hp : p.Prime) (hD : F.Raises D) (hT : ∀ v, orbit D v p = v)
    {v z : A} {l : List ℕ} (h : F.Word D v l z)
    (cols : List (List ℕ)) (hn : ∀ bs ∈ cols, bs ≠ [])
    (hl : 2 ≤ l.length) (he : l.Perm cols.flatten) (q : A →+ A) :
    ordered cols p • q z = 0 := by
  have he₁ := he.length_eq
  have he₂ := he.sum_eq
  by_cases hwt : 2 * cols.flatten.length + cols.flatten.sum ≤ p+1
  · have hk := kill_image hp D (F.nil D hD) hT
    have hz : p • z = 0 := by
      rcases F.word_torsion D hk h with ⟨hl',_⟩ | hz
      · rw [hl'] at hl
        simp at hl
      · exact hz
    apply nonlinear_zero hp hn (by omega) hwt
    rw [← map_nsmul, hz, map_zero]
  · have hm := F.word_mem D hD h
    have hz := F.cutoff (2*l.length+l.sum) _ (by omega) hm
    rw [hz, map_zero, smul_zero]

end Filtration

end Kourovka1490.Power
