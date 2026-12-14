import K814.Peel
import K814.Iter

/-!
# Splitting off the last coordinate

Write each element as a power of a fixed lift followed by a kernel element.
In a product the first kernel element is conjugated by the second exponent.
-/

namespace K814

structure HallSplit {G : Type} [Group G] (w : G → ℕ) (n : ℕ) where
  f : G →* Multiplicative ℤ
  t : G
  lift : f t = Multiplicative.ofAdd 1
  below : ∀ x, f x = 1 ↔ w x ≤ n

namespace HallSplit
variable {G : Type} [Group G] {n : ℕ} {w : G → ℕ} (D : HallSplit w n)

abbrev K := D.f.ker
def wk (x : D.K) : ℕ := w x.val
def a (x : G) : ℤ := (D.f x).toAdd

theorem a_mul (x y : G) : D.a (x * y) = D.a x + D.a y := by
  simp only [a, map_mul, toAdd_mul]

theorem a_pow (m : ℤ) : D.a (D.t ^ m) = m := by
  simp [a, D.lift]

theorem a_zero (x : G) : D.a x = 0 ↔ w x ≤ n := D.below x

theorem a_ker (x : D.K) : D.a x.val = 0 := x.property

theorem bounded (x : D.K) : D.wk x ≤ n := (D.below x.val).mp x.property

def tail (x : G) : D.K :=
  ⟨D.t ^ (-D.a x) * x, by
    change D.a (D.t ^ (-D.a x) * x) = 0
    rw [D.a_mul, D.a_pow, neg_add_cancel]⟩

def shift (b : ℤ) (x : D.K) : D.K :=
  ⟨D.t ^ (-b) * x.val * D.t ^ b, by
    change D.a (D.t ^ (-b) * x.val * D.t ^ b) = 0
    rw [D.a_mul, D.a_mul, D.a_pow, D.a_pow, D.a_ker, add_zero, neg_add_cancel]⟩

theorem tail_val (x : G) : (D.tail x).val = D.t ^ (-D.a x) * x := rfl

theorem tail_low (x : G) (hx : w x ≤ n) : (D.tail x).val = x := by
  simp [D.tail_val, (D.a_zero x).mpr hx]

theorem tail_split (m : ℤ) (x : D.K) : D.tail (D.t ^ m * x.val) = x := by
  apply Subtype.ext
  rw [D.tail_val, D.a_mul, D.a_pow, D.a_ker, add_zero, zpow_neg, inv_mul_cancel_left]

theorem split_tail (x : G) : D.t ^ D.a x * (D.tail x).val = x := by
  rw [D.tail_val, zpow_neg, mul_inv_cancel_left]

theorem tail_mul (x y : G) :
    D.tail (x*y) = D.shift (D.a y) (D.tail x) * D.tail y := by
  apply Subtype.ext
  change D.t ^ (-D.a (x*y)) * (x*y) =
    (D.t ^ (-D.a y) * (D.tail x).val * D.t ^ D.a y) * (D.tail y).val
  rw [D.a_mul, neg_add_rev, zpow_add, D.tail_val, D.tail_val]
  group

theorem shift_zero (x : D.K) : D.shift 0 x = x := by
  apply Subtype.ext
  simp [shift]

theorem shift_add (a b : ℤ) (x : D.K) :
    D.shift (a+b) x = D.shift b (D.shift a x) := by
  apply Subtype.ext
  simp only [shift, neg_add_rev, zpow_add, mul_assoc]

theorem shift_mul (b : ℤ) (x y : D.K) :
    D.shift b (x*y) = D.shift b x * D.shift b y := by
  apply Subtype.ext
  simp [shift, zpow_neg, mul_assoc]

theorem shift_one (b : ℤ) : D.shift b 1 = 1 := by
  apply Subtype.ext
  simp [shift, zpow_neg]

variable {r : G → G → Prop}

theorem indexing (hw : Indexing r (n + 1) w) :
    Indexing (fun x y : D.K => r x.val y.val) n D.wk := by
  refine ⟨fun x y => hw.level _ _, D.bounded, fun x => ?_⟩
  exact (hw.zero x.val).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

theorem top (hw : Indexing r (n + 1) w) : w D.t = n + 1 := by
  have high : ¬ w D.t ≤ n := by
    intro low
    have eq : D.a (D.t ^ (1 : ℤ)) = 0 := by rw [zpow_one]; exact (D.a_zero _).mpr low
    rw [D.a_pow] at eq
    contradiction
  have := hw.bounded D.t
  omega

/-- The difference between a kernel element and a conjugate is strictly lower. -/
theorem shifted_drop (s : ISeries r) (hw : Indexing r (n+1) w)
    (b : ℤ) (x : D.K) (hx : x ≠ 1) :
    D.wk (x * (D.shift b x)⁻¹) < D.wk x := by
  have h : x.val ≠ 1 := fun e => hx (Subtype.ext e)
  have lt := lt_of_not_ge (mt (hw.level _ _).mpr (s.central x.val (D.t ^ (-b)) h))
  simpa [wk, shift, zpow_neg, mul_assoc] using lt

theorem shift_level (s : ISeries r) (hw : Indexing r (n+1) w)
    (b : ℤ) (x : D.K) : D.wk (D.shift b x) = D.wk x := by
  have le (z : ℤ) (u : D.K) : D.wk (D.shift z u) ≤ D.wk u := by
    by_cases hu : u = 1
    · rw [hu, D.shift_one]
    have lt := D.shifted_drop s hw z u hu
    have cmp := ((D.indexing hw).level _ _).mpr lt.le
    have rel := s.mul (s.trans (s.inv _) cmp) (s.refl u.val)
    apply ((D.indexing hw).level _ _).mp
    simpa using rel
  refine le_antisymm (le b x) ?_
  simpa only [← D.shift_add, add_neg_cancel, D.shift_zero] using le (-b) (D.shift b x)

theorem shift_coord (s : ISeries r) (hw : Indexing r (n+1) w)
    (C : Chart D.wk) (b : ℤ) (x : D.K) (i : ℕ) (hi : D.wk x ≤ i) :
    C.c (D.shift b x) i = C.c x i := by
  by_cases hx : x = 1
  · rw [hx, D.shift_one]
  let d := x * (D.shift b x)⁻¹
  have lt : D.wk d < i := (D.shifted_drop s hw b x hx).trans_le hi
  have eq := C.sum d (D.shift b x) i (Or.inl lt.le)
  rw [C.above d i lt, zero_add, show d * D.shift b x = x by simp [d]] at eq
  exact eq.symm

end HallSplit
end K814
