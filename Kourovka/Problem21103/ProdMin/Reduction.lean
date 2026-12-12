import ProdMin.Color
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup

namespace ProdMin

structure Reduction (A : Alphabet) where
  red : ℕ → List A.I → Option (List A.I)
  empty : ∀ n, red n [] = none
  single : ∀ n i, red n [i] = some [i]
  sq : ∀ n i, red n [i,i] = none
  result : ∀ n w v, red n w = some v → v = [] ∨ v = w
  deadL : ∀ n u v, u ≠ [] → v ≠ [] → red n u ≠ some u → red n (u ++ v) = none
  deadR : ∀ n u v, u ≠ [] → v ≠ [] → red n v ≠ some v → red n (u ++ v) = none
  lower : ∀ n w, red (n+1) w ≠ some w → red n w = none
  nodup : ∀ n w, red n w = some w → w.Nodup
  star : ∀ n i w, w ≠ [] → (∀ j ∈ w, A.c j i = none) →
    red n ([i] ++ w) = none ∧ red n (w ++ [i]) = none

structure Groups (A : Alphabet) (R : Reduction A) where
  N : ℕ → Type
  grp : ∀ n, Group (N n)
  h : ∀ n, N (n+1) →* N n
  z : ∀ n, N n
  nz : ∀ n, z n ≠ 1
  hz : ∀ n, h n (z (n+1)) = 1
  x : ∀ n, A.I → N n
  xne : ∀ n i, x n i ≠ 1
  bond : ∀ n i, h n (x (n+1) i) = x n i
  view : ∀ n, N n → Finset (List A.I)
  live : ∀ n a w, w ∈ view n a → w ≠ [] ∧ R.red n w = some w
  nonempty : ∀ n a, a ≠ 1 → a ≠ z n → (view n a).Nonempty
  H : ∀ n, A.I → Subgroup (N n)
  above : ∀ n i a, a ∈ H n i → ∀ w ∈ view n a, ∀ j ∈ w, i < j
  xin : ∀ n i j, i < j → x n j ∈ H n i
  commute : ∀ n i a, (∀ w ∈ view n a, ∀ j ∈ w, A.c j i = none) →
    x n i * a = a * x n i
  detect : ∀ n a b u v, u ∈ view n a → v ∈ view n b →
    (∀ w ∈ view n a, ∀ r ∈ view n b, R.red n (w ++ r) =
      (if w = u ∧ r = v then some [] else none) ∧ R.red n (r ++ w) = none) →
    a * b = z n * (b * a)

attribute [instance] Groups.grp
end ProdMin
