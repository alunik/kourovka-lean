import K2148.CommAxis
import K2148.Walk
import Mathlib.Data.Fintype.Pigeonhole

/-! Four-point estimates for a discrete thin Cayley metric. -/
namespace K2148.Cay.AxisMetric

variable {G : Type} [Group G] {X : Cay G} {D : ℕ}

/-- Twice the Gromov product, using only integer distances. -/
def excess (X : Cay G) (x a b : G) := X.d x a + X.d x b - X.d a b

def err (D : ℕ) := 4*D+1

theorem excess_eq (X : Cay G) (x a b : G) :
    excess X x a b + X.d a b = X.d x a + X.d x b := by
  have h := X.tri a x b
  rw [X.symm a x] at h
  exact Nat.sub_add_cancel h

theorem excess_symm (X : Cay G) (x a b : G) : excess X x a b = excess X x b a := by
  unfold excess
  rw [X.symm a b, Nat.add_comm]

theorem thin_side (ht : X.Thin D) {a b p : G} (h : X.Between a b p) (y : G) :
    X.d a p + X.d p y ≤ X.d a y + 2*D ∨ X.d b p + X.d p y ≤ X.d b y + 2*D := by
  obtain ⟨q,hq,hpq⟩ := ht a b y p h
  have hqp := X.symm p q
  rcases hq with hq | hq
  · left
    unfold Between at hq
    have := X.tri a q p
    have := X.tri p q y
    omega
  · right
    unfold Between at hq
    have := X.tri b q p
    have := X.tri p q y
    rw [X.symm y q, X.symm q b, X.symm y b] at hq
    omega

theorem compare_between (ht : X.Thin D) {a b p : G} (h : X.Between a b p) (y : G)
    {r : ℕ} (h₁ : X.d a y ≤ X.d a p + r) (h₂ : X.d a p ≤ X.d a y + r) :
    X.d p y ≤ excess X y a b + r + 2*D := by
  have he := excess_eq X y a b
  rw [X.symm y a, X.symm y b] at he
  have hd := thin_side ht h y
  unfold Between at h
  rw [X.symm p b] at h
  omega

theorem four (ht : X.Thin D) (a b y w : G) :
    X.d a b + X.d y w ≤ X.d a y + X.d b w + err D ∨
    X.d a b + X.d y w ≤ X.d a w + X.d b y + err D := by
  have h₁ := X.tri b a y
  have h₂ := X.tri a b y
  rw [X.symm b a] at h₁
  let i := (X.d a b + X.d a y - X.d b y) / 2
  obtain ⟨p,hp,h⟩ := X.split a b i (by unfold i; omega)
  have hy := thin_side ht (show X.Between a b p from h) y
  have hw := thin_side ht (show X.Between a b p from h) w
  have hyw := X.tri y p w
  rw [X.symm y p] at hyw
  rw [X.symm p b] at h
  unfold i at hp
  unfold err
  omega

theorem product (ht : X.Thin D) (x a b c : G) :
    excess X x a c ≤ excess X x a b + err D ∨
    excess X x c b ≤ excess X x a b + err D := by
  have h := four ht a b x c
  rw [X.symm a x, X.symm b x, X.symm b c] at h
  have := excess_eq X x a c
  have := excess_eq X x c b
  have := excess_eq X x a b
  omega

end K2148.Cay.AxisMetric
