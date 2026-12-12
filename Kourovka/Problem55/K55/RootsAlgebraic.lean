import K55.RootsFG
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.RingTheory.Norm.Defs

/-!
In a finitely generated extension, an element with roots of all dyadic orders is algebraic.
For a transcendental element x the field of elements algebraic over k(x) is finite over k(x).
Norms of the alleged roots there would give an impossible divisibility of degrees.
-/

namespace K55

open IntermediateField

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

theorem roots_in_algebraicClosure (x : algebraicClosure k E)
    (h : ∀ n : ℕ, ∃ y : E, y ^ (2 ^ n : ℕ) = (x : E)) :
    ∀ n : ℕ, ∃ y : algebraicClosure k E, y ^ (2 ^ n : ℕ) = x := by
  intro n
  obtain ⟨y, hy⟩ := h n
  have hy' : IsAlgebraic k y := by
    apply IsAlgebraic.of_pow (n := 2 ^ n) (pow_pos (by decide) _)
    rw [hy]
    exact mem_algebraicClosure_iff.mp x.property
  exact ⟨⟨y, mem_algebraicClosure_iff.mpr hy'⟩, Subtype.ext (by simpa using hy)⟩

private theorem intDegree_pow (x : RatFunc k) (n : ℕ) :
    (x ^ n).intDegree = n * x.intDegree := by
  by_cases hx : x = 0
  · subst x
    cases n <;> simp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hx) hx, ih,
      Nat.cast_succ, add_mul, one_mul]

private theorem degree_dvd_of_root {a b : ℕ} {z : RatFunc k}
    (h : z ^ a = RatFunc.X ^ b) : a ∣ b := by
  have e := congrArg RatFunc.intDegree h
  rw [intDegree_pow, intDegree_pow, RatFunc.intDegree_X, mul_one] at e
  exact Int.natCast_dvd_natCast.mp ⟨z.intDegree, e.symm⟩

/-- A field element with roots of all dyadic orders is algebraic over any field
over which the given extension is finitely generated. -/
theorem isAlgebraic_of_all_dyadic_roots (k : Type*) [Field k] [Algebra k E]
    [Algebra.EssFiniteType k E] {x : E}
    (h : ∀ n : ℕ, ∃ y : E, y ^ (2 ^ n : ℕ) = x) : IsAlgebraic k x := by
  by_contra hx
  let F := k⟮x⟯
  let L := algebraicClosure F E
  let a := AdjoinSimple.gen k x
  have ha : algebraMap F E a = x := rfl
  let u : L := ⟨x, mem_algebraicClosure_iff.mpr (ha ▸ isAlgebraic_algebraMap a)⟩
  have hax : algebraMap F L a = u := rfl
  have : Algebra.EssFiniteType F E := Algebra.EssFiniteType.of_comp k F E
  have : Module.Finite F L := finite_algebraicClosure F E
  let d := Module.finrank F L
  have hd : 0 < d := Module.finrank_pos
  obtain ⟨y, hy⟩ := roots_in_algebraicClosure u h d
  have hn : Algebra.norm F y ^ (2 ^ d : ℕ) = a ^ d := by
    rw [← map_pow, hy, ← hax, Algebra.norm_algebraMap]
  let e := (RatFunc.algEquivOfTranscendental x hx).symm
  have hr : (e (Algebra.norm F y)) ^ (2 ^ d : ℕ) = (RatFunc.X : RatFunc k) ^ d := by
    rw [← map_pow, hn, map_pow]
    exact congrArg (· ^ d) (RatFunc.algEquivOfTranscendental_symm_gen x hx)
  exact (Nat.not_le.mpr d.lt_two_pow_self) (Nat.le_of_dvd hd (degree_dvd_of_root hr))

end K55
