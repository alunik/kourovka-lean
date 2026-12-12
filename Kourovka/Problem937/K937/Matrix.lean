import Mathlib

/-!
The congruence kernels below form a family of finite 2-groups. Every finitely
generated subgroup of their product is finite, but the family has unbounded
derived length.
-/

namespace K937
namespace MatrixFamily

open Matrix TrivSqZeroExt
open scoped commutatorElement

abbrev B := ZMod 2
abbrev M (R : Type) := Matrix (Fin 3) (Fin 3) R

/-- Data retained while adjoining successive independent dual numbers. -/
structure Stage where
  R : Type
  [ring : CommRing R]
  [fin : Finite R]
  [alg : Algebra B R]
  π : R →+* B
  twice : ∀ x : R, x + x = 0
  fourth : ∀ x : R, x ^ 4 = x ^ 2
  twoPow : ∀ g : M R, π.mapMatrix g = 1 → ∃ k : ℕ, g ^ (2 ^ k) = 1

attribute [instance] Stage.ring Stage.fin Stage.alg

def base : Stage where
  R := B
  π := RingHom.id B
  twice := by decide
  fourth := by decide
  twoPow g hg := ⟨0, by simpa using hg⟩

abbrev D (C : Stage) := TrivSqZeroExt C.R C.R

def first (C : Stage) : D C →+* C.R :=
  (TrivSqZeroExt.fstHom C.R C.R C.R).toRingHom

lemma sq_dual (C : Stage) (x : D C) : x ^ 2 = inl (x.fst ^ 2) := by
  ext
  · simp [sq]
  · simp [sq, smul_eq_mul, mul_comm, C.twice]

lemma twice_dual (C : Stage) (x : D C) : x + x = 0 := by
  ext <;> simp [C.twice]

lemma sq_matrix (C : Stage) (g : M (D C)) (hg : (first C).mapMatrix g = 1) :
    g ^ 2 = 1 := by
  let N := g - 1
  have hN : (first C).mapMatrix N = 0 := by
    rw [show N = g - 1 from rfl, map_sub, hg, map_one, sub_self]
  have hfst (i j : Fin 3) : (N i j).fst = 0 :=
    congrArg (fun W : M C.R => W i j) hN
  have hnil : N * N = 0 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro l _
    ext <;> simp [hfst]
  have hchar : N + N = 0 := by
    apply Matrix.ext
    intro i j
    exact twice_dual C (N i j)
  calc
    g ^ 2 = (N + 1) ^ 2 := by simp [N]
    _ = 1 := by simp [sq, add_mul, mul_add, hnil, ← add_assoc, hchar]

def next (C : Stage) : Stage where
  R := D C
  fin := inferInstanceAs (Finite (C.R × C.R))
  π := C.π.comp (first C)
  twice := twice_dual C
  fourth x := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, sq_dual, sq_dual]
    simp only [fst_inl, ← pow_mul]
    exact congrArg inl (C.fourth _)
  twoPow g hg := by
    obtain ⟨k, hk⟩ := C.twoPow ((first C).mapMatrix g) hg
    refine ⟨k + 1, ?_⟩
    rw [pow_succ, pow_mul]
    apply sq_matrix
    rwa [map_pow]

/-- A product of n successive infinitesimals, nonzero in the nth extension. -/
theorem longProduct (n : ℕ) :
    ∃ (C : Stage) (l : List C.R), l.length = n ∧ (∀ x ∈ l, C.π x = 0) ∧ l.prod ≠ 0 := by
  induction n with
  | zero => exact ⟨base, [], rfl, by simp, one_ne_zero (α := B)⟩
  | succ n ih =>
    obtain ⟨C, l, hl, hker, hn⟩ := ih
    let f : C.R →+* D C := inlHom C.R C.R
    refine ⟨next C, inr (1 : C.R) :: l.map f, ?_, ?_, ?_⟩
    · change (inr (1 : C.R) :: l.map f : List (D C)).length = n + 1
      rw [List.length_cons, List.length_map, hl]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact map_zero C.π
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact hker _ hy
    · change (inr (1 : C.R) :: l.map f).prod ≠ (0 : D C)
      rw [List.prod_cons, ← map_list_prod, mul_comm]
      change TrivSqZeroExt.inl l.prod * inr (1 : C.R) ≠ (0 : D C)
      rw [inl_mul_inr, smul_eq_mul, mul_one]
      exact fun h => hn (congrArg TrivSqZeroExt.snd h)

abbrev Stage.P (C : Stage) : Subgroup (M C.R)ˣ :=
  (Units.map (C.π.mapMatrix : M C.R →+* M B).toMonoidHom).ker

def rep (C : Stage) : C.P →* M C.R :=
  (Units.coeHom _).comp C.P.subtype

theorem rep_inj (C : Stage) : Function.Injective (rep C) :=
  fun _ _ h => Subtype.ext (Units.ext h)

theorem pgroup (C : Stage) : IsPGroup 2 C.P := by
  intro g
  obtain ⟨k, hk⟩ := C.twoPow (rep C g) (congrArg Units.val g.property)
  exact ⟨k, rep_inj C (by rw [map_pow, map_one, hk])⟩


/-- The elementary matrix at (i,j) lifts to the kernel for an infinitesimal entry. -/
theorem trans_mem (C : Stage) (i j : Fin 3) (hij : i ≠ j) (x : C.R) (hx : C.π x = 0) :
    ∃ g : C.P, rep C g = Matrix.transvection i j x := by
  let u : (M C.R)ˣ := Matrix.GeneralLinearGroup.transvection i j hij x
  refine ⟨⟨u, ?_⟩, rfl⟩
  apply Units.ext
  change C.π.mapMatrix (Matrix.transvection i j x) = (1 : M B)
  rw [Matrix.transvection, map_add, map_one]
  simp [hx]

lemma trans_comm (C : Stage) (i k j : Fin 3) (hkj : k ≠ j)
    (hij : i ≠ j) (x y : C.R) (g h : C.P)
    (hg : rep C g = Matrix.transvection i k x)
    (hh : rep C h = Matrix.transvection k j y) :
    rep C ⁅g, h⁆ = Matrix.transvection i j (x * y) := by
  have iden : ⁅g, h⁆ * (h * g) = g * h := by
    rw [commutatorElement_def]
    group
  suffices e : rep C ⁅g, h⁆ * rep C (h * g) =
      Matrix.transvection i j (x * y) * rep C (h * g) by
    have q := congrArg (fun w => w * rep C (h * g)⁻¹) e
    simpa only [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] using q
  rw [← map_mul, iden, map_mul, map_mul, hg, hh]
  simp [Matrix.transvection, Matrix.add_mul, Matrix.mul_add, hij.symm, hkj.symm]
  abel

theorem deep (C : Stage) (d : ℕ) (l : List C.R) (hl : l.length = 2 ^ d)
    (hker : ∀ x ∈ l, C.π x = 0) (i j : Fin 3) (hij : i ≠ j) :
    ∃ g ∈ Subgroup.derivedSeries C.P d, rep C g = Matrix.transvection i j l.prod := by
  induction d generalizing l i j with
  | zero =>
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨g, hg⟩ := trans_mem C i j hij x (hker x (by simp))
    exact ⟨g, Subgroup.mem_top g, by simpa using hg⟩
  | succ d ih =>
    obtain ⟨k, hik, hkj⟩ : ∃ k : Fin 3, i ≠ k ∧ k ≠ j := by
      fin_cases i <;> fin_cases j <;> decide
    rw [pow_succ, mul_two] at hl
    obtain ⟨g, gd, hg⟩ := ih (l.take (2 ^ d)) (by simp [hl])
      (fun x hx => hker x (List.mem_of_mem_take hx)) i k hik
    obtain ⟨h, hd, hh⟩ := ih (l.drop (2 ^ d)) (by simp [hl])
      (fun x hx => hker x (List.mem_of_mem_drop hx)) k j hkj
    refine ⟨⁅g,h⁆, Subgroup.commutator_mem_commutator gd hd, ?_⟩
    rw [trans_comm C i k j hkj hij _ _ g h hg hh, ← List.prod_append,
        List.take_append_drop]

theorem unbounded (d : ℕ) :
    ∃ C : Stage, Subgroup.derivedSeries C.P d ≠ ⊥ := by
  obtain ⟨C, l, hl, hk, hn⟩ := longProduct (2 ^ d)
  refine ⟨C, fun hz => ?_⟩
  obtain ⟨g, gd, hg⟩ := deep C d l hl hk 0 1 (by decide)
  rw [hz, Subgroup.mem_bot] at gd
  rw [gd, map_one] at hg
  have eq := congrArg (fun w : M C.R => w 0 1) hg
  exact hn (by simpa [Matrix.transvection, Matrix.one_apply] using eq.symm)


abbrev RingProduct (C : ℕ → Stage) := ∀ n, (C n).R
abbrev All (C : ℕ → Stage) := ∀ n, (C n).P

open Polynomial in
lemma integral (C : ℕ → Stage) (x : RingProduct C) : IsIntegral B x := by
  refine ⟨X ^ 4 - X ^ 2, monic_X_pow_sub (by rw [degree_X_pow]; norm_cast), ?_⟩
  rw [eval₂_sub, eval₂_pow, eval₂_pow, eval₂_X, sub_eq_zero]
  exact funext fun n => (C n).fourth (x n)

def entry (C : ℕ → Stage) (x : All C) (i j : Fin 3) : RingProduct C :=
  fun n => rep (C n) (x n) i j

lemma entry_mul (C : ℕ → Stage) (x y : All C) (i j : Fin 3) :
    entry C (x * y) i j = ∑ k, entry C x i k * entry C y k j := by
  funext n
  simp [entry, Finset.sum_apply, Matrix.mul_apply]

/-- An arbitrary finite tuple and its inverses use finitely many integral entries.
These generate a finite algebra, which also contains the entries of every word. -/
theorem locallyFinite (C : ℕ → Stage) (s : Finset (All C)) :
    (Subgroup.closure (s : Set (All C)) : Set (All C)).Finite := by
  let t : Set (RingProduct C) :=
    Set.range (fun z : (↥s × Fin 3 × Fin 3) => entry C z.1.1 z.2.1 z.2.2) ∪
    Set.range (fun z : (↥s × Fin 3 × Fin 3) => entry C z.1.1⁻¹ z.2.1 z.2.2)
  have ht : t.Finite := (Set.finite_range _).union (Set.finite_range _)
  let S := Algebra.adjoin B t
  have : Module.Finite B S :=
    Algebra.finite_adjoin_of_finite_of_isIntegral ht (fun x _ => integral C x)
  have : Finite S := Module.finite_of_finite B
  let Good (x : All C) := ∀ i j, entry C x i j ∈ S
  have hmul (x y : All C) (hx : Good x) (hy : Good y) : Good (x * y) := by
    intro i j
    rw [entry_mul]
    exact S.sum_mem fun k _ => S.mul_mem (hx i k) (hy k j)
  have good (x : All C) (hx : x ∈ Subgroup.closure (s : Set (All C))) : Good x := by
    induction hx using Subgroup.closure_induction_left with
    | one =>
      intro i j
      have hj : entry C 1 i j = if i = j then (1 : RingProduct C) else 0 := by
        funext n
        by_cases h : i = j <;> simp [entry, h]
      rw [hj]
      split
      · exact S.one_mem
      · exact S.zero_mem
    | mul_left a ha b _ hb =>
      exact hmul a b (fun i j => Algebra.subset_adjoin
        (Or.inl ⟨(⟨a, ha⟩, i, j), rfl⟩ : entry C a i j ∈ t)) hb
    | inv_mul_cancel a ha b _ hb =>
      exact hmul a⁻¹ b (fun i j => Algebra.subset_adjoin
        (Or.inr ⟨(⟨a, ha⟩, i, j), rfl⟩ : entry C a⁻¹ i j ∈ t)) hb
  let f : Subgroup.closure (s : Set (All C)) → Fin 3 → Fin 3 → S :=
    fun x i j => ⟨entry C x.1 i j, good _ x.2 i j⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  funext n
  apply rep_inj
  apply Matrix.ext
  intro i j
  exact congrFun (congrArg Subtype.val (congrFun (congrFun h i) j)) n

theorem insoluble (C : ℕ → Stage)
    (h : ∀ d, Subgroup.derivedSeries (C d).P d ≠ ⊥) : ¬ Group.IsSolvable (All C) := by
  rintro ⟨d, hd⟩
  let f : All C →* (C d).P := ⟨⟨fun x => x d, rfl⟩, fun _ _ => rfl⟩
  have hf : Function.Surjective f := Function.surjective_eval d
  apply h d
  rw [← Subgroup.map_derivedSeries_eq hf, hd, Subgroup.map_bot]

end MatrixFamily

open MatrixFamily in
theorem matrixFamily :
    ∃ (P : ℕ → Type) (_ : ∀ n, Group (P n)),
      (∀ n, Finite (P n)) ∧ (∀ n, IsPGroup 2 (P n)) ∧
      (∀ s : Finset (∀ n, P n),
        (Subgroup.closure (s : Set (∀ n, P n)) : Set (∀ n, P n)).Finite) ∧
      ¬ Group.IsSolvable (∀ n, P n) := by
  choose C hC using unbounded
  exact ⟨fun n => (C n).P, fun n => inferInstanceAs (Group (C n).P),
    fun n => inferInstanceAs (Finite (C n).P), fun n => pgroup (C n),
    locallyFinite C, insoluble C hC⟩

end K937

