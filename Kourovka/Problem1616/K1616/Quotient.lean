import K1616.Interface

noncomputable section
open scoped Classical

namespace K1616
namespace GradedQuotient

private lemma mon_one : mon 1 = 1 := rfl

private lemma mon_mul (u v : Word) : mon (u * v) = mon u * mon v := by
  simp [mon]

private lemma pair_zero (p : Poly) : pair p 0 = 0 := by
  simp [pair]

private lemma pair_add (p x y : Poly) : pair p (x + y) = pair p x + pair p y := by
  simp [pair, Finsupp.sum, mul_add, Finset.sum_add_distrib]

private lemma pair_smul (p x : Poly) (a : ℚ) : pair p (a • x) = a * pair p x := by
  simp only [pair, Finsupp.sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  simp [mul_left_comm]

private lemma pair_single (p : Poly) (w : Word) (a : ℚ) :
    pair p (MonoidAlgebra.single w a) = p.coeff w * a := by
  unfold pair Finsupp.sum
  rw [Finset.sum_eq_single w]
  · simp
  · intro v _ hv
    simp [hv.symm]
  · intro hw
    have h0 := Finsupp.notMem_support_iff.mp hw
    simp [h0]

variable {P : ℕ → Poly} {x y : Poly}

private lemma killed_add (hx : killed P x) (hy : killed P y) : killed P (x + y) := by
  intro e u v
  rw [mul_add, add_mul, pair_add, hx e u v, hy e u v, zero_add]

private lemma killed_smul (a : ℚ) (hx : killed P x) : killed P (a • x) := by
  intro e u v
  rw [mul_smul_comm, smul_mul_assoc, pair_smul, hx e u v, mul_zero]

private lemma killed_left (x : Poly) (hy : killed P y) : killed P (x * y) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [killed, pair_zero]
  | add a b ha hb =>
    rw [add_mul]
    exact killed_add ha hb
  | single w a =>
    have h : (MonoidAlgebra.single w a : Poly) = a • mon w := by
      simp [mon]
    rw [h, smul_mul_assoc]
    apply killed_smul
    intro e u v
    simpa only [mon_mul, mul_assoc] using hy e (u * w) v

private lemma killed_right (y : Poly) (hx : killed P x) : killed P (x * y) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp [killed, pair_zero]
  | add a b ha hb =>
    rw [mul_add]
    exact killed_add ha hb
  | single w a =>
    have h : (MonoidAlgebra.single w a : Poly) = a • mon w := by
      simp [mon]
    rw [h, mul_smul_comm]
    apply killed_smul
    intro e u v
    simpa only [mon_mul, mul_assoc] using hx e u (w * v)

/-- A polynomial vanishes in the quotient precisely when every two-sided test kills it. -/
private def tests (P : ℕ → Poly) : TwoSidedIdeal Poly :=
  TwoSidedIdeal.mk' {f | killed P f}
    (by simp [killed, pair_zero])
    (fun hx hy => killed_add hx hy)
    (fun hx => by simpa using killed_smul (-1) hx)
    (fun hy => killed_left _ hy)
    (fun hx => killed_right _ hx)

private abbrev rel (P : ℕ → Poly) := (tests P).ringCon
private abbrev S (P : ℕ → Poly) := (rel P).Quotient
private abbrev π (P : ℕ → Poly) : Poly →+* S P := (rel P).mk'

private lemma π_zero (P : ℕ → Poly) (f : Poly) : π P f = 0 ↔ killed P f := by
  refine ((rel P).eq (a := f) (b := 0)).trans ?_
  change killed P (f - 0) ↔ killed P f
  rw [sub_zero]

private def wordDegree : Word →* Polynomial Poly where
  toFun w := Polynomial.monomial w.length (mon w)
  map_one' := by simp [mon_one]
  map_mul' := by
    intro u v
    rw [Polynomial.monomial_mul_monomial, FreeMonoid.length_mul, mon_mul]

private def degree : Poly →ₐ[ℚ] Polynomial Poly :=
  MonoidAlgebra.lift ℚ (Polynomial Poly) Word wordDegree

private lemma degree_single (w : Word) (a : ℚ) :
    degree (MonoidAlgebra.single w a) =
      Polynomial.monomial w.length (MonoidAlgebra.single w a) := by
  rw [degree, MonoidAlgebra.lift_single]
  change a • Polynomial.monomial w.length (mon w) = _
  rw [Polynomial.smul_monomial]
  simp [mon]

/-- A homogeneous test in a fixed context only sees a single homogeneous component. -/
private lemma tested_degree {p : Poly} {L : ℕ} (hp : Homog L p)
    (f : Poly) (u v : Word) (n : ℕ) :
    pair p (mon u * (degree f).coeff n * mon v) =
      if u.length + n + v.length = L then pair p (mon u * f * mon v) else 0 := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp [pair_zero]
  | add x y hx hy =>
    simp only [map_add, Polynomial.coeff_add, mul_add, add_mul, pair_add, hx, hy]
    split <;> simp
  | single w a =>
    rw [degree_single, Polynomial.coeff_monomial]
    by_cases h : p.coeff (u * w * v) = 0
    · split_ifs <;> simp [mon, pair_single, pair_zero, h]
    · have hw : (u * w * v).length = L := hp _ h
      rw [FreeMonoid.length_mul, FreeMonoid.length_mul] at hw
      by_cases h' : w.length = n
      · subst n
        simp [hw]
      · have hL : u.length + n + v.length ≠ L := by omega
        simp [h', hL, pair_zero]

private lemma killed_degree (hP : Witnesses P) (hx : killed P x) (n : ℕ) :
    killed P ((degree x).coeff n) := by
  intro e u v
  obtain ⟨L, hL⟩ := hP.2.1 e
  rw [tested_degree hL, hx e u v]
  simp

private def projected (P : ℕ → Poly) : Poly →+* Polynomial (S P) :=
  (Polynomial.mapRingHom (π P)).comp degree.toRingHom

private lemma projected_coeff (P : ℕ → Poly) (f : Poly) (n : ℕ) :
    (projected P f).coeff n = π P ((degree f).coeff n) :=
  Polynomial.coeff_map _ _

private lemma test_kernel (hP : Witnesses P) : rel P ≤ RingCon.ker (projected P) := by
  intro x y h
  have hd : killed P (x - y) := h
  rw [RingCon.ker_apply, ← sub_eq_zero, ← map_sub (projected P) x y]
  apply Polynomial.ext
  intro n
  rw [projected_coeff, Polynomial.coeff_zero, π_zero]
  exact killed_degree hP hd n

private def grading (hP : Witnesses P) : S P →+* Polynomial (S P) :=
  (rel P).lift (projected P) (test_kernel hP)

private lemma grading_mk (hP : Witnesses P) (f : Poly) :
    grading hP (π P f) = projected P f := rfl

private lemma projected_single (P : ℕ → Poly) (w : Word) (a : ℚ) :
    projected P (MonoidAlgebra.single w a) =
      Polynomial.monomial w.length (π P (MonoidAlgebra.single w a)) := by
  change (degree _).map (π P) = _
  rw [degree_single, Polynomial.map_monomial]

private lemma grading_eval (hP : Witnesses P) (a : S P) : (grading hP a).eval 1 = a := by
  obtain ⟨f, rfl⟩ := (rel P).mk'_surjective a
  change (grading hP (π P f)).eval 1 = π P f
  rw [grading_mk]
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Polynomial.eval_add, hx, hy, map_add]
  | single w a => rw [projected_single, Polynomial.eval_monomial, one_pow, mul_one]

private lemma degree_const (f : Poly) : ((degree f).coeff 0).coeff 1 = f.coeff 1 := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w a =>
    rw [degree_single, Polynomial.coeff_monomial]
    by_cases hw : w = 1 <;> simp [hw]

private lemma killed_const (hP : Witnesses P) (hx : killed P x) : x.coeff 1 = 0 := by
  have h := hx 0 1 1
  rw [hP.1, mon_one, one_mul, mul_one] at h
  simpa [pair, MonoidAlgebra.one_def] using h

private lemma grading_nil (hP : Witnesses P) (a : S P)
    (ha : (grading hP a).coeff 0 = 0) : IsNilpotent a := by
  obtain ⟨f, rfl⟩ := (rel P).mk'_surjective a
  change (grading hP (π P f)).coeff 0 = 0 at ha
  rw [grading_mk, projected_coeff, π_zero] at ha
  have h := killed_const hP ha
  rw [degree_const] at h
  obtain ⟨j, hj⟩ := hP.2.2.2 f h
  refine ⟨j, ?_⟩
  change (π P f) ^ j = 0
  rw [← map_pow, π_zero]
  exact hj

private def letter (P : ℕ → Poly) (b : Bool) := π P (mon (FreeMonoid.of b))

private lemma grading_letter (hP : Witnesses P) (b : Bool) :
    grading hP (letter P b) = Polynomial.monomial 1 (letter P b) := by
  unfold letter mon
  rw [grading_mk, projected_single, FreeMonoid.length_of]

private lemma lift_word (P : ℕ → Poly) (w : Word) :
    FreeMonoid.lift (fun b : Bool => if b then letter P true else letter P false) w =
      π P (mon w) := by
  induction w using FreeMonoid.inductionOn' with
  | one => rw [mon_one, map_one, map_one]
  | of_mul c w hw =>
    rw [map_mul, FreeMonoid.lift_eval_of, hw, mon_mul, map_mul]
    cases c <;> rfl

private lemma surviving (hP : Witnesses P) (n : ℕ) :
    letter P false *
      FreeMonoid.lift (fun b : Bool => if b then letter P true else letter P false)
        (foldW n true) ≠ 0 := by
  rw [lift_word, letter, ← map_mul, ← mon_mul, Ne, π_zero]
  intro hk
  obtain ⟨e, u, v, huv⟩ := hP.2.2.1 n
  have h := hk e u v
  rw [← mon_mul, ← mon_mul, mon, pair_single, huv, one_mul] at h
  exact one_ne_zero h

end GradedQuotient

open GradedQuotient in
theorem quotient_example {P : ℕ → Poly} (hP : Witnesses P) : RingExample := by
  refine ⟨S P, inferInstance, inferInstance, grading hP, ?_, grading_nil hP,
    letter P false, letter P true, grading_letter hP false, grading_letter hP true,
    surviving hP⟩
  exact Function.LeftInverse.injective
    (g := fun p : Polynomial (S P) => p.eval 1) (grading_eval hP)

end K1616
